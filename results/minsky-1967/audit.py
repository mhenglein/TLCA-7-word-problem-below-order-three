"""Check the Minsky declarations and example after building +FrontierResearch.Minsky."""
from collections import defaultdict
import json
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1] / "formal"
ROOT = FORMAL / "FrontierResearch"
FILES = [ROOT / "Minsky.lean", *sorted((ROOT / "Minsky").glob("*.lean"))]
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def lean(path):
    proc = subprocess.run(["lake", "env", "lean", str(path)], cwd=FORMAL,
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode or "warning:" in proc.stdout:
        raise SystemExit(proc.stdout or "Lean failed")
    return proc.stdout


def names(path):
    source = path.read_text()
    if re.search(r"\b(?:sorry|admit|native_decide|axiom|unsafe)\b", source):
        raise SystemExit(f"forbidden token in {path.name}")
    (space,) = re.findall(r"^namespace (\S+)", source, re.M)
    for name in re.findall(r"^(?:def|theorem|abbrev|structure|inductive) (\S+)", source, re.M):
        yield f"{space}.{name}"


def audit():
    targets = [name for path in FILES for name in names(path)]
    examples = HERE / "Example.lean"
    sample = list(names(examples))
    with tempfile.TemporaryDirectory() as tmp:
        probe = Path(tmp) / "Audit.lean"
        lines = [examples.read_text()]
        for name in targets + sample:
            lines += [f"#check @{name}", f"#print axioms {name}"]
        probe.write_text("\n".join(lines) + "\n")
        log = lean(probe)
    print(log, end="")
    results = defaultdict(list)
    for name in targets + sample:
        match = re.search(rf"'{re.escape(name)}' (?:does not depend on any axioms"
                          r"|depends on axioms: \[([^]]*)\])", log)
        if not match:
            raise SystemExit(f"missing axiom report for {name}")
        axioms = set((match[1] or "").replace(",", " ").split())
        if not axioms <= ALLOWED:
            raise SystemExit(f"unexpected axioms for {name}: {axioms - ALLOWED}")
        key = ",".join(sorted(axioms)) or "none"
        results[key].append(name.removeprefix("FrontierResearch.Minsky."))
    inventory = json.loads((HERE / "axioms.json").read_text())
    if {key: sorted(names) for key, names in results.items()} != inventory:
        raise SystemExit("exact declaration / axiom inventory mismatch")
    expected = (HERE / "executions.txt").read_text().splitlines()
    if not expected or log.splitlines()[:len(expected)] != expected:
        raise SystemExit("execution mismatch")
    print(f"Checked {len(targets)} named declarations in {len(FILES)} modules"
          f" and {len(sample)} example declarations.")
    for key, group in sorted(results.items()):
        print(len(group), key)


if __name__ == "__main__":
    audit()
