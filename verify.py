"""Rebuild local Lean modules and compare all reference outputs offline."""
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile

root = pathlib.Path(__file__).resolve().parent
os.chdir(root)
if not __debug__:
    raise RuntimeError("Enable Python assertions")
mods = ("Value Channels Witness Counting Formula Three Verdict "
        "LocalTest Realize MaskCheck ScanCost Grouped Lower SignedLeaves "
        "Cube BinaryBase TreeDefs Profile WordCount TreeSem BlockWords LiftTree Idle "
        "ParityEval Partition Relabel Normalize Achieve HardInputs Forbidden ExactQueries Depth").split()
deps = ["TMI/" + n for n in
        "ActivationRelicTwoAxisTime ObservableDifference FutureQuestions LateConcept SelfDistinction Continuation".split()]
if {p.stem for p in root.glob("*.lean")} != set(mods + ["Audit", "Examples"]):
    raise ValueError("Unexpected module inventory")
import hashlib
for line in pathlib.Path("SHA256SUMS").read_text().splitlines():
    digest, name = line.split("  ", 1)
    if hashlib.sha256(pathlib.Path(name).read_bytes()).hexdigest() != digest:
        raise ValueError(name)
print("Companion manifest PASS",flush=True)
with tempfile.TemporaryDirectory(prefix="od7-") as tmp:
    b = pathlib.Path(tmp)
    (b/"TMI").mkdir()
    env = dict(os.environ, LEAN_PATH=str(b))
    def lean(*args):
        p = subprocess.run(["lean",*args],cwd=b,env=env,stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT,text=True)
        if p.returncode:
            print(p.stdout,flush=True)
            raise SystemExit(p.returncode)
        return p.stdout
    (b/"lean-toolchain").write_bytes(pathlib.Path("lean-toolchain").read_bytes())
    version = lean("--version").strip()
    if "4.31.0-rc1" not in version:
        raise RuntimeError("Expected the pinned Lean version")
    print(version,flush=True)
    names = []
    for m in deps+mods:
        code = pathlib.Path(m+".lean").read_text()
        if re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|sorryAx)\b',code):
            raise ValueError("Unexpected token in "+m)
        if m in mods:
            names.extend(re.findall(r"^theorem (\w+)",code,re.M))
        (b/(m+".lean")).write_text(code)
        lean("-DwarningAsError=true","-o",m+".olean",m+".lean")
    if len(set(names)) != len(names) or len(names) != 242:
        raise RuntimeError(f"Unexpected theorem inventory: {len(names)}")
    audit = "import Depth\nopen TMI.Value\n" + "".join(
        "#print axioms "+n+"\n" for n in names)
    if audit != pathlib.Path("Audit.lean").read_text():
        raise ValueError("Audit.lean is out of sync")
    (b/"Audit.lean").write_text(audit)
    report = lean("-DwarningAsError=true","Audit.lean")
    print(report,end="")
    for name in names:
        line, = [l for l in report.splitlines() if l.startswith("'TMI.Value."+name+"' ")]
        if "does not depend on any axioms" not in line:
            ax = re.search(r'axioms: \[(.*?)\]',line).group(1).split(", ")
            if not set(ax) <= {"propext","Quot.sound","Classical.choice"}:
                raise RuntimeError(line)
    (b/"Examples.lean").write_bytes(pathlib.Path("Examples.lean").read_bytes())
    print(lean("-DwarningAsError=true","--run","Examples.lean"), end="")
    print("Clean Lean build and axiom audit PASS:",len(names),"named results",flush=True)
for command, expected in [("check_direct.py","direct-results.json"),
                          ("check_parity.py","parity-results.json"),
                          ("hard_inputs.py","hard-results.json"),
                          ("check_words.py","word-results.json")]:
    out = subprocess.check_output([sys.executable,command])
    if out != pathlib.Path(expected).read_bytes():
        raise RuntimeError(expected+" differs")
    print(command, "PASS", flush=True)
from experiment import run
from compression import run as compress
from count import exhaustive
read = lambda file: json.loads(pathlib.Path(file).read_text())
assert json.loads(json.dumps(run())) == read("census.json")
assert compress() == read("compression.json")
expected = read("counts.json")
assert len(expected)==6 and sum(v["pairs"] for v in expected.values())==62
for key,v in expected.items():
    assert exhaustive(*map(int,key.split("x")))==v
print("Preprint v6 baseline PASS")
