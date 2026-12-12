"""Rebuild every local module, check each named axiom report, replay exact tests."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
MODULES = {
    "ShapleyValue": [
        "Hed.shapley_exact"
    ],
    "Movement": [
        "Hed.sh_iff",
        "Hed.test",
        "Hed.no_core",
        "Hed.no_entry"
    ],
    "Pairs": [
        "Hed.PairGame.pair_formula",
        "Hed.PairGame.pair_iff"
    ],
    "Signed": [
        "Hed.PairGame.bad_pay",
        "Hed.PairGame.clean_stable",
        "Hed.PairGame.clean_move"
    ],
    "Backups": [
        "Hed.PairGame.fund_stable",
        "Hed.PairGame.key_shape"
    ],
    "Tally": [
        "Hed.PairGame.key_cap",
        "Hed.PairGame.funded_gate",
        "Hed.PairGame.large_gain"
    ],
    "Divide": [
        "Hed.PairGame.stable_apart",
        "Hed.PairGame.isolates",
        "Hed.PairGame.unmatched_pay"
    ],
    "Unpin": [
        "Hed.PairGame.no_escape",
        "Hed.PairGame.extract"
    ],
    "Locks": [
        "Hed.PairGame.start_valid",
        "Hed.PairGame.start_nonneg",
        "Hed.PairGame.start_clear"
    ],
    "Block": [
        "Hed.PairGame.Shift.fund",
        "Hed.PairGame.Shift.apart_of",
        "Hed.PairGame.Shift.empty",
        "Hed.PairGame.prescribed",
        "Hed.PairGame.existence"
    ],
    "Formula": [
        "Hed.PairGame.SAT.number",
        "Hed.PairGame.SAT.unsat_iff",
        "Hed.PairGame.SAT.specified_shapley",
        "Hed.PairGame.SAT.exists_shapley"
    ],
    "Certificate": [
        "Hed.PairGame.bridge",
        "Hed.PairGame.certified",
        "Hed.PairGame.sign_certificate"
    ],
    "Parse": [
        "Hed.PairGame.normal_form",
        "Hed.PairGame.unique_label",
        "Hed.PairGame.SAT.correspondence"
    ]
}
CASES = ["reduction", "count_audit", "signed", "core_example"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def main():
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    require("version 4.33.1," in version, "expected Lean 4.33.1")
    require({f.stem for f in (ROOT / "lean").glob("*.lean")} == set(MODULES),
            "unexpected Lean source list")
    done = 0
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_NUM_THREADS="2")
        extra = [str(Path(x).resolve()) for x in env.get("LEAN_PATH", "").split(os.pathsep) if x]
        env["LEAN_PATH"] = os.pathsep.join([tmp] + extra)
        for module, expected in MODULES.items():
            src = ROOT / "lean" / (module + ".lean")
            data = src.read_text()
            forbidden = (r"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by|partial|"
                         r"extern|run_tac|elab|macro)\b")
            require(not re.search(forbidden, data), module + ": prohibited syntax")
            (Path(tmp) / src.name).write_text(data)
            proc = subprocess.run(["lean", "-DwarningAsError=true", "-o", module + ".olean", src.name],
                                  cwd=tmp, env=env, capture_output=True, text=True)
            log = (proc.stdout + proc.stderr).strip()
            print(log, flush=True)
            require(proc.returncode == 0 and not re.search(r"warning:|error:|sorryAx", log),
                    module + ": compilation")
            reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
            require(len(reports) == data.count("#print axioms") and [n for n, _ in reports] == expected,
                    module + ": unexpected axiom report")
            for name, axioms in reports:
                require(set(axioms.split(", ")) <= ALLOWED, name + ": nonstandard dependency")
                done += 1
    print(f"PASS {len(MODULES)} source modules; {done} named axiom checks", flush=True)
    for name in CASES:
        path = ROOT / "verification" / (name + ".py")
        got = subprocess.check_output([sys.executable, "-B", str(path)])
        require(got == path.with_suffix(".json").read_bytes(), name + ": output mismatch")
        print(f"PASS {name}.py: exact output matches", flush=True)


if __name__ == "__main__":
    main()
