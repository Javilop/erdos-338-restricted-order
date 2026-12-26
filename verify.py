#!/usr/bin/env python3
"""Check the shared definitions, results, controls and kernel replay for Erdős 338."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import time
from urllib.request import Request, urlopen



ROOT = Path(__file__).resolve().parent
PROJECT = json.loads((ROOT / "project.json").read_bytes())
N = PROJECT["number"]
REVIEW = "Audit"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def run(cwd, *args, capture=False):
    return sp.run(args, cwd=cwd, check=True, text=True,
                  stdout=sp.PIPE if capture else None).stdout


def git(cwd, *args):
    return run(cwd, "git", "--no-optional-locks", "-c", "pack.threads=1",
               "-c", "index.threads=1", *args, capture=True).strip()


def retry(action):
    for attempt in range(3):
        try:
            return action()
        except (sp.CalledProcessError, OSError):
            if attempt == 2:
                raise
            time.sleep(2 ** attempt)


def checkout(path, url, revision, folder=""):
    path.mkdir(parents=True, exist_ok=True)
    require(url.startswith("https://github.com/") and re.fullmatch("[0-9a-f]{40}", revision),
            "Only pinned public GitHub sources are expected")
    git(path, "init", "-q")
    git(path, "remote", "add", "origin", url)
    if folder:
        git(path, "sparse-checkout", "init", "--no-cone" if folder[0] == "/*" else "--cone")
        git(path, "sparse-checkout", "set", *folder)
    retry(lambda: git(path, "fetch", "-q", "--depth=1", "--no-tags",
                      *(["--filter=blob:none"] if folder else []), "origin", revision))
    retry(lambda: git(path, "checkout", "-q", "--detach", revision))
    require(git(path, "rev-parse", "HEAD") == revision, f"Revision mismatch in {path.name}")
    require(not git(path, "status", "--porcelain"), f"Dirty checkout: {path.name}")
    print("Verified", path.name, revision)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def screen(text, name):
    # This additional check does not replace the kernel checks below.
    code = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", text, flags=re.S))
    forbidden = r"\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|run_cmd)\b"
    require(not re.search(forbidden, code), f"Unexpected token in {name}")
    require(not re.search(r"\bimport\s+Question\b", code), "Statement-only import")


def download(url, expected):
    def fetch():
        with urlopen(Request(url, headers={"User-Agent": "Lean-source-review"}), timeout=80) as r:
            return r.read()
    data = retry(fetch)
    require(digest(data) == expected, f"Source mismatch at {url}")
    return data


def check_pins(repo):
    files = {}
    for row in (ROOT / "sources.sha256").read_text().splitlines():
        h, name = row.split("  ", 1)
        p = repo / name
        require(not p.is_symlink() and p.resolve().is_relative_to(repo) and name not in files,
                "Invalid source path")
        require(digest(p.read_bytes()) == h, f"Source mismatch {name}")
        files[name] = h
    return files


def reports(text, expected):
    rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text)
    require([name for name, _ in rows] == expected and len(set(expected)) == len(expected),
            "Missing, duplicate or unexpected axiom report")
    for name, value in rows:
        actual = {v.strip() for v in value.split(",")} if value else set()
        require(actual <= STANDARD, f"Unexpected dependency for {name}: {actual}")


def signature(body, name):
    return body.split("theorem " + name, 1)[1].split(" :=", 1)[0].strip()


def compact(text):
    return "".join(text.split())


def compare(fc, defs, part1, main, decision, four, bridge):
    def definition(src, name):
        return compact(src.split("def " + name + " ", 1)[1].split("\n\n", 1)[0])
    for name in ("HasOrder", "HasRestrictedOrder", "basisOrder", "restrictedOrder"):
        require(definition(fc, name) == definition(defs, name), "Definition " + name)
    for src, name in [(part1, "erdos_338"), (main, "erdos_338.variants.bounded_by_order"),
                      (part1, "erdos_338.variants.basis_after_finite_removal"),
                      (part1, "erdos_338.variants.same_order_after_finite_removal"),
                      (decision, "erdos_338.variants.eq_order")]:
        require(compact(signature(fc, name + " ")) == compact(signature(src, name + " ")), name)

    # Compare Four.eq_order directly after changing only the single catalogue
    # answer reference to the local answer. The Lean bridge below the source
    # checks independently proves definitional equality of that answer.
    slot = "erdos_338.variants.eq_order.answer"
    eq = signature(fc, "erdos_338.variants.eq_order ")
    require(eq.count(slot) == 1, "Ambiguous catalogue answer")
    require(four.count("theorem eq_order :") == 1, "Ambiguous Four.eq_order")
    require(compact(signature(four, "eq_order ")) == compact(eq.replace(slot, "answer")),
            "Four.eq_order differs after the one permitted answer substitution")
    require(compact(signature(bridge, "erdos_338.variants.eq_order ")) == compact(eq),
            "FCGraph.eq_order differs")
    for name in ("HasOrder", "HasRestrictedOrder", "basisOrder", "restrictedOrder"):
        require(definition(fc, name) == definition(bridge, name), "Bridge definition " + name)
    # Pin the local proposal as a proposal. It is not part of upstream FC.
    start = bridge.find("def IsDistinctSum ")
    stop = bridge.find("\n\ntheorem same_HasOrder", start)
    require(0 < start < stop, "Missing bridge answer block")
    require(digest(bridge[start:stop].encode()) ==
            "27bd13af3171760cfb38ea75a8844aba8202077f0baebb4e332f496b8369ae8c",
            "Changed graph proposal in FCGraph.lean")


def prepare(repo):
    checkout(repo, "https://github.com/" + PROJECT["repo"], PROJECT["commit"])
    expected = ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "LICENSE", "CITATION.cff"]
    expected += [n.replace(".", "/") + ".lean" for n in PROJECT["imports"]]
    require(len(expected) == len(set(expected)) == 16, "Incomplete import closure")
    pins = check_pins(repo)
    require(set(pins) == set(expected), "Manifest completeness")
    require((repo / "lean-toolchain").read_bytes() == (ROOT / "lean-toolchain").read_bytes(),
            "Different toolchain")
    pkg = json.loads((repo / "lake-manifest.json").read_bytes())["packages"]
    require([p["rev"] for p in pkg if p["name"] == "mathlib"] == [PROJECT["mathlib"]],
            "Different Mathlib revision")
    review = (ROOT / "Audit.lean").read_text()
    require(review.count("  fail_if_success\n    have _changed : _target") == PROJECT["controls"] ==
            review.count("  let _target : Prop"), "Control count")
    require(re.findall(r"^#print axioms ([\w.]+)$", review, re.M) == PROJECT["reports"],
            "Report order")
    modules, graph = set(), {}
    for name in PROJECT["imports"] + PROJECT["order"]:
        root = ROOT if name in PROJECT["order"] else repo
        text = (root / (name.replace(".", "/") + ".lean")).read_text()
        screen(text, name)
        require(name not in graph, "Duplicate module")
        deps = []
        for dep in re.findall(r"^(?:(?:public|meta|private) )*import ([\w.]+)\s*$", text, re.M):
            if dep.startswith("Mathlib."):
                modules.add(dep)
            else:
                require(dep in graph, "Local dependency missing " + dep)
                deps.append(dep)
        graph[name] = deps
    todo, reached = [REVIEW], set()
    while todo:
        node = todo.pop()
        if node not in reached:
            reached.add(node)
            todo.extend(graph[node])
    require(reached == set(graph) and len(modules) == PROJECT["modules"], "Unexpected dependency graph")
    url = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{PROJECT['fc_commit']}/"
    fc = download(url + "FormalConjectures/ErdosProblems/338.lean", PROJECT["fc_digest"]).decode()
    data = [(repo / ("Erdos338/" + name + ".lean")).read_text() for name in ["Defs", "Part1", "Main"]]
    data.append((ROOT / "Decision.lean").read_text())
    data.extend((ROOT / f).read_text() for f in ("Four.lean", "FCGraph.lean"))
    compare(fc, *data)
    checks = [(0,"S.card ≤ h","S.card < h"), (0,"S.card ≤ t","S.card = t"),
              (0,"⨅ (h : ℕ)", "⨆ (h : ℕ)"), (0,"⨅ (t : ℕ)", "⨆ (t : ℕ)"),
              (1, "↔ erdos_338.answer A", "→ erdos_338.answer A"),
              (2, "HasRestrictedOrder A (f h)", "HasRestrictedOrder A (f (h+1))"),
              (1, "theorem erdos_338.variants.basis_after_finite_removal :\n    ∀ A",
               "theorem erdos_338.variants.basis_after_finite_removal :\n    ∃ A"),
              (1, "theorem erdos_338.variants.same_order_after_finite_removal :\n    ∀ A",
               "theorem erdos_338.variants.same_order_after_finite_removal :\n    ∃ A"),
              (3, "↔ erdos_338.variants.eq_order.answer", "→ erdos_338.variants.eq_order.answer")]
    checks += [
        (4, "↔ answer A", "→ answer A"),
        (4, "restrictedOrder A = basisOrder A", "restrictedOrder A ≠ basisOrder A"),
        (4, "∀ A : Set ℕ, (∃ h, HasOrder A h)", "∀ A : Set ℕ, (∀ h, HasOrder A h)"),
        (5, "S.card ≤ h", "S.card < h"),
        (5, "a ∈ A ∧ 0 < a", "a ∈ A ∧ 0 ≤ a"),
        (5, "i < j ∧ j < m", "i ≤ j ∧ j < m"),
        (5, "↔ erdos_338.variants.eq_order.answer", "→ erdos_338.variants.eq_order.answer"),
    ]
    for index, first, second in checks:
        require(first in data[index], "Missing text control " + first)
        changed = list(data)
        changed[index] = changed[index].replace(first, second)
        try:
            compare(fc, *changed)
        except RuntimeError:
            continue
        raise RuntimeError("Missed altered relation or proposition " + first)
    print("PASS 16 pinned files, 11 upstream modules, four shared definitions, five FC targets plus Four.eq_order and FCGraph, 16 text controls")
    return sorted(modules)



def libraries(work, repo, modules):
    math = work / "mathlib"
    checkout(math, "https://github.com/leanprover-community/mathlib4", PROJECT["mathlib"])
    require((math / "lean-toolchain").read_bytes() == (ROOT / "lean-toolchain").read_bytes(),
            "Toolchain mismatch")
    folders = [math]
    for lib in json.loads((math / "lake-manifest.json").read_bytes())["packages"]:
        name = lib["name"]
        require(re.fullmatch(r"\w+", name), name)
        dest = math / ".lake/packages" / name
        checkout(dest, lib["url"], lib["rev"])
        folders.append(dest)
    require(len(folders) == 9 and len(modules) == PROJECT["modules"], "Incomplete import set")
    cache = work / "cache"
    os.environ["MATHLIB_CACHE_DIR"] = str(cache)
    retry(lambda: run(math, "lake", "exe", "cache", "get", *modules))
    for folder in folders:
        require(not git(folder, "status", "--porcelain", "--untracked-files=no"), "Edited dependency")
    return [p / ".lake/build/lib/lean" for p in folders]


def separate_controls(folder):
    raw = (ROOT / "Audit.lean").read_text()
    out = ["import Audit", "open Filter Erdos338 Erdos338.Hausdorff Erdos338.Overlap Erdos338.Overlap.Scales Erdos338.Overlap.Stencil"]
    lines = []
    example = ""
    for line in raw.splitlines():
        if line.startswith("example "):
            example = line
            continue
        if example and not example.endswith(":= by"):
            example += " " + line.strip()
            continue
        if not example:
            continue
        if line.startswith("  let _target : Prop"):
            out.extend(["set_option maxHeartbeats 2400000 in", example])
        if line.startswith("    have _changed"):
            out.append(line[2:])
            lines.append(len(out))
            out.append("  trivial")
        elif line.startswith("  ") and "fail_if_success" not in line and "trivial" not in line:
            out.append(line)
    require(len(lines) == PROJECT["controls"], "Incorrect number of separate controls")
    (folder / "Altered.lean").write_text("\n".join(out) + "\n")
    trial = sp.run(["lean", "-j1", "-s65520", "-DmaxErrors=400", "-E", "hasSorry", "Altered.lean"], cwd=folder,
                   text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
    (folder / "altered.log").write_text(trial.stdout)
    errors = re.findall(r"^Altered\.lean:(\d+):\d+: error: (.*)$", trial.stdout, re.M)
    ok = [int(i) for i, err in errors if err.startswith("Type mismatch")]
    if trial.returncode != 1 or ok != lines or len(errors) != len(ok) or trial.stdout.count("error:") != len(lines):
        print(trial.stdout)
        raise RuntimeError("Incorrect failures in altered target checks")
    print("PASS", len(ok), "isolated type mismatches at predicted locations")


def prove(folder, repo, libs):
    folder.mkdir()
    os.environ["LEAN_PATH"] = os.pathsep.join(map(str, [folder, *libs]))
    for mod in PROJECT["imports"] + PROJECT["order"]:
        name = mod.replace(".", "/")
        local = mod in PROJECT["order"]
        source = (ROOT if local else repo) / (name + ".lean")
        dest = folder / (name + ".lean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, dest)
        flags = ["-DwarningAsError=true"] if local else []
        run_result = sp.run(["lean", "-j1", "-s65520", "-E", "hasSorry", *flags, "-Dformat.width=1000000", "-o",
                             name + ".olean", name + ".lean"], cwd=folder, text=True,
                            stdout=sp.PIPE, stderr=sp.STDOUT)
        print(run_result.stdout)
        require(run_result.returncode == 0, "Compilation failed in " + name)
        print("PASS source compilation", name)
    text = run_result.stdout
    reports(text, PROJECT["reports"])
    for bad in ["", text.replace("propext", "sorryAx", 1)]:
        try:
            reports(bad, PROJECT["reports"])
        except RuntimeError:
            continue
        raise RuntimeError("Bad axiom report accepted")
    print("PASS", len(PROJECT["reports"]), "axiom reports, two negative report checks")
    separate_controls(folder)
    run(folder, "leanchecker", "--fresh", "-v", REVIEW)
    print("PASS fresh kernel replay including all imports.")



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true", help="compare texts without running Lean")
    args = parser.parse_args()
    work = ROOT / ".work"
    work.mkdir(exist_ok=False)
    os.environ.pop("LEAN_PATH", None)
    os.environ.update(LEAN_NUM_THREADS="1", MATHLIB_NO_CACHE_ON_UPDATE="1", OMP_NUM_THREADS="1")
    repo = work / "upstream"
    modules = prepare(repo)
    if args.sources_only:
        print("Source checks only. Lean has not been run.")
        return
    version = run(ROOT, "lean", "--version", capture=True)
    require(PROJECT["lean_commit"] in version and "version 4.36.0," in version, "Lean version")
    print(version)
    prove(work / "proof", repo, libraries(work, repo, modules))


if __name__ == "__main__":
    main()
