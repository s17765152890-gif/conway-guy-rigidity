"""Compile Jung's certificates in dependency order using the pinned Lake environment."""
from pathlib import Path
import os
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / "scripts"))
from verify import build_env, check_axioms, run

folder = root / "fixed-total-audit"
local = folder / "local-minimum"
modules = [
    root / "research-718-scale/seven-proof/Coverage.lean",
    folder / "FixedTotal.lean",
    local / "BoundCore.lean",
    *(local / f"BoundRows{i}.lean" for i in range(0, 78, 3)),
    local / "BoundTable.lean",
    local / "Minimum.lean",
    local / "Entry.lean",
    local / "Persistence.lean",
]

def main():
    env = build_env()
    run(["lake", "build", "Class718", "ConwayGuy"], env)
    lean, paths = run([
        "lake", "env", sys.executable, "-c",
        "import os, shutil; print(shutil.which('lean')); print(os.environ['LEAN_PATH'])"
    ], env).splitlines()
    with tempfile.TemporaryDirectory(dir=folder) as cache:
        env["LEAN_PATH"] = cache + os.pathsep + paths
        outputs = []
        for src in modules:
            print("Checking", src.name, flush=True)
            obj = Path(cache) / (src.stem + ".olean")
            outputs.append(run([lean, "-j1", "-o", str(obj), str(src)], env))
        audit = "\n".join(outputs)
        print(audit)
        check_axioms(audit, min_lines=20, label="Jung certificates")
        for name in ("FixedTotal.Jung13.regression", "JungMinimum.minimum2567", "JungEntry.entry_iff",
                     "JungPersistence.persistent_collision"):
            if f"'{name}'" not in audit:
                raise RuntimeError(f"Missing audit for {name}")

if __name__ == "__main__":
    main()
