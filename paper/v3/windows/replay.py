"""Replay the window proofs and check the first-collision rows, using one Lean job."""

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parent
EXTRA = "LumenSelector"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REQUEST = re.compile(r"^\s*#print\s+axioms\s+(\S+)", re.M)
REPORT = re.compile(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", re.M)


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def inventory():
    files = sorted(ROOT.rglob("*.lean"))
    paths = {p.stem: p for p in files}
    require(len(files) == len(paths) == 142, "Expected 142 distinct Lean source files.")
    for name in ("ExportRows", EXTRA, "cross_check_rows", "gap_profile_check"):
        ext = ".py" if name.endswith(("rows", "check")) else ".lean"
        require((ROOT / (name + ext)).is_file(), "Missing " + name + ext)
    modules = {}
    visiting = set()

    def visit(name):
        if name in modules:
            return
        require(name in paths and name not in visiting, "Missing or cyclic import: " + name)
        visiting.add(name)
        path = paths[name]
        src = path.read_text(encoding="utf-8-sig")
        require(not re.search(r"\b(?:sorry|admit|native_decide|axiom)\b", src), "Forbidden token in " + name)
        for dep in re.findall(r"^import\s+(\S+)", src, re.M):
            if dep != "Mathlib.Data.Nat.Notation":
                visit(dep)
        visiting.remove(name)
        modules[name] = (path, REQUEST.findall(src))

    for name in sorted(set(paths) - {EXTRA, "ExportRows"}):
        visit(name)
    require(len(modules) == 140 and sum(len(req) for _, req in modules.values()) == 572,
            "Expected 140 proof modules with 572 axiom queries.")
    visit(EXTRA)
    require(len(modules[EXTRA][1]) == 3, "Expected 3 selector queries.")
    print("Inventory: 140 proof modules / 572 queries + 1 selector / 3 queries; 1 exporter", flush=True)
    return modules


def audit(name, req, text):
    reports = REPORT.findall(text)
    require(len(reports) == len(req), f"{name}: got {len(reports)} reports for {len(req)} queries")
    for query, (decl, axioms) in zip(req, reports):
        require(decl == query or decl.endswith("." + query), f"{name}: expected {query}, found {decl}")
        found = {a.strip() for a in axioms.split(",") if a.strip()}
        require(found <= ALLOWED, f"{decl}: unexpected axioms {found - ALLOWED}")


def replay(modules, repo, lean, build):
    packages = repo / ".lake" / "packages"
    require(packages.is_dir(), "Missing .lake/packages under " + str(repo))
    libs = [p / ".lake/build/lib/lean" for p in sorted(packages.iterdir()) if p.is_dir()]
    require(any((p / "Mathlib/Data/Nat/Notation.olean").is_file() for p in libs),
            "Build Mathlib.Data.Nat.Notation in the dependency checkout first.")
    build.mkdir(exist_ok=True, parents=True)
    require(not any(build.iterdir()), "The build directory must be empty.")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [build] + libs)))

    def run(*args):
        proc = subprocess.run([lean, "-j1", *args], cwd=repo, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              encoding="utf-8")
        require(proc.returncode == 0, proc.stdout)
        return proc.stdout

    version = run("--version").strip()
    print(version, flush=True)
    require(re.search(r"\bversion 4\.19\.0\b", version), "Expected Lean 4.19.0.")
    with (build / "axioms.txt").open("w", encoding="utf-8") as log:
        for i, (name, (path, req)) in enumerate(modules.items(), 1):
            print(f"[{i}/141] {name} ({len(req)})", flush=True)
            text = run("--root=" + str(path.parent), "-o", build / (name + ".olean"), path)
            log.write(f"== {name} ==\n{text}\n")
            log.flush()
            audit(name, req, text)
    print("Axiom reports verified: 140/572 + selector 1/3", flush=True)
    rows = run("--root=" + str(ROOT), ROOT / "ExportRows.lean")
    require(len(rows.splitlines()) == 7042, "Expected 7042 exported rows.")
    out = build / "GapRows.txt"
    out.write_text(rows, encoding="utf-8")
    checked = subprocess.run([sys.executable, "-I", "-B", "-c",
                              "import runpy,sys;sys.path.insert(0,sys.argv.pop(1));"
                              "sys.argv.pop(0);runpy.run_path(sys.argv[0],run_name='__main__')",
                              ROOT, ROOT / "cross_check_rows.py", out],
                             cwd=build, check=True, stdout=subprocess.PIPE, encoding="utf-8")
    print(checked.stdout, end="")
    require("LEAN-PYTHON ROWS PASS: 7042 " in checked.stdout, "Incomplete row comparison.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", action="store_true", help="check source counts and imports only")
    parser.add_argument("--repo", type=Path, help="Lake project with built mathlib dependencies")
    parser.add_argument("--lean", default="lean", help="Lean 4.19.0 executable")
    parser.add_argument("--build", type=Path, help="empty output directory to keep artifacts")
    args = parser.parse_args()
    modules = inventory()
    if args.inventory:
        return
    require(args.repo is not None, "Pass --repo with a prepared dependency checkout.")
    repo = args.repo.resolve()
    lean = str(Path(args.lean).resolve()) if Path(args.lean).is_file() else args.lean
    if args.build:
        replay(modules, repo, lean, args.build.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="cg-windows-") as tmp:
            replay(modules, repo, lean, Path(tmp))


if __name__ == "__main__":
    main()
