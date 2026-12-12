"""End-to-end verification and axiom audit script for ConwayGuyRigidity.

Checks:
1. Static scan: no `sorry`, `admit`, `native_decide`, custom `axiom`, or `unsafe` in any `.lean` file.
2. Kernel build: `lake build` succeeds across all library targets.
3. Axiom audit: `lake env lean Audit.lean` succeeds and every listed theorem uses only standard Lean axioms.
4. Independent computational scripts: `overlap.py`, `probe3.py`, and `search.py` pass with exit code 0.
"""
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_PATTERNS = [
    (re.compile(r"\bsorry\b"), "sorry"),
    (re.compile(r"\badmit\b"), "admit"),
    (re.compile(r"\bnative_decide\b"), "native_decide"),
    (re.compile(r"(?m)^\s*axiom\b"), "custom axiom"),
    (re.compile(r"\bunsafe\b"), "unsafe"),
]


def strip_lean_comments(src: str) -> str:
    # Remove block comments /- ... -/ and line comments -- ...
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    src = re.sub(r"--[^\n]*", "", src)
    return src


def check_static_hygiene() -> None:
    lean_files = sorted(ROOT.glob("*.lean"))
    lean_files += sorted((ROOT / "bohman-audit").glob("*.lean"))
    research_dir = ROOT / "research-718-scale"
    if research_dir.is_dir():
        lean_files += sorted(research_dir.rglob("*.lean"))
    assert lean_files, "No .lean files found"
    for path in lean_files:
        cleaned = strip_lean_comments(path.read_text(encoding="utf-8"))
        for pat, label in FORBIDDEN_PATTERNS:
            if pat.search(cleaned):
                raise RuntimeError(f"Forbidden construct ({label}) found in {path.relative_to(ROOT)}")
    print(f"[OK] Static hygiene passed ({len(lean_files)} Lean files, 0 forbidden constructs)")


def build_env() -> dict:
    env = os.environ.copy()
    local_elan = ROOT / ".elan"
    if local_elan.is_dir():
        env["ELAN_HOME"] = str(local_elan)
        env["PATH"] = str(local_elan / "bin") + os.pathsep + env.get("PATH", "")
    return env


def run(cmd: list[str], env: dict) -> str:
    if cmd[0] == "lake":
        cmd = [shutil.which("lake", path=env["PATH"]) or "lake", *cmd[1:]]
    proc = subprocess.run(
        cmd,
        cwd=ROOT,
        env=env,
        encoding="utf-8",
        capture_output=True,
    )
    if proc.returncode != 0:
        sys.stderr.write(proc.stdout)
        sys.stderr.write(proc.stderr)
        raise RuntimeError(f"Command failed ({proc.returncode}): {' '.join(cmd)}")
    return proc.stdout


def check_axioms(audit_out: str, min_lines: int = 18, label: str = "Axiom audit") -> None:
    lines = [l.strip() for l in audit_out.splitlines() if "depends on axioms:" in l or "does not depend on any axioms" in l]
    assert len(lines) >= min_lines, f"Expected >= {min_lines} axiom lines, got {len(lines)}:\n{audit_out}"
    for line in lines:
        if "does not depend on any axioms" in line:
            continue
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", line)
        if not m:
            raise RuntimeError(f"Unexpected axiom output: {line}")
        axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
        disallowed = axioms - ALLOWED_AXIOMS
        if disallowed:
            raise RuntimeError(f"Disallowed axioms {disallowed} in: {line}")
    print(f"[OK] {label} passed ({len(lines)} declarations; standard axioms only)")


def check_research_718_scale(env: dict) -> None:
    rdir = ROOT / "research-718-scale"
    if not rdir.is_dir():
        return
    cache = rdir / "build"
    cache.mkdir(exist_ok=True)
    probe = run(
        ["lake", "env", sys.executable, "-c", "import os, shutil; print(shutil.which('lean')); print(os.environ['LEAN_PATH'])"],
        env,
    ).splitlines()
    lean_bin, lean_path = probe[0].strip(), probe[1].strip()
    renv = env.copy()
    renv["LEAN_PATH"] = f"{cache}{os.pathsep}{lean_path}"
    lean_out_parts = []
    print("[..] Verifying research-718-scale Lean modules ...")
    lean_out_parts.append(run([lean_bin, "-o", str(cache / "Scale.olean"), str(rdir / "Scale.lean")], renv))
    for name in ("SixSlots.lean", "Boundary.lean", "EightRetained.lean", "ResidueChamber.lean"):
        lean_out_parts.append(run([lean_bin, str(rdir / name)], renv))
    check_axioms("\n".join(lean_out_parts), min_lines=13, label="research-718-scale axiom audit")
    print("[..] Running research-718-scale/seven_probe.py ...")
    run([sys.executable, str(rdir / "seven_probe.py")], env)
    print("[OK] seven_probe.py passed")


def main() -> None:
    check_static_hygiene()
    env = build_env()
    print("[..] Running lake build ...")
    run(["lake", "build"], env)
    print("[OK] lake build succeeded")
    print("[..] Running Audit.lean ...")
    audit_out = run(["lake", "env", "lean", "Audit.lean"], env)
    check_axioms(audit_out)
    for theorem in ("BohmanAudit.theorem1", "BohmanAudit.full_row"):
        if f"'{theorem}'" not in audit_out:
            raise RuntimeError(f"Missing axiom audit for {theorem}")
    for script in ("search.py", "overlap.py", "probe3.py"):
        print(f"[..] Running {script} ...")
        run([sys.executable, script], env)
        print(f"[OK] {script} passed")
    check_research_718_scale(env)
    print("\nALL CHECKS PASSED.")


if __name__ == "__main__":
    main()
