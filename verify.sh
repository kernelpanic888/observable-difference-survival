#!/bin/bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
export LEAN_PATH="$PWD"
unset LEAN_SRC_PATH
python3 - <<'PY'
import re,pathlib
if not __debug__: raise RuntimeError("Enable Python assertions")
from experiment import run
import json
assert json.loads(json.dumps(run()))==json.loads(pathlib.Path('census.json').read_text())
from compression import run as compress
assert compress()==json.loads(pathlib.Path("compression.json").read_text())
print("Three-way verdicts, census and deletion checks PASS")
from count import exhaustive
expected=json.loads(pathlib.Path("counts.json").read_text())
assert len(expected)==6 and sum(v['pairs'] for v in expected.values())==62
for key,v in expected.items():
    assert exhaustive(*map(int,key.split('x')))==v
assert expected['3x3']['minimal']==372
print("Independent minimal-log enumeration PASS, 62 partition pairs")
decl=[]
for path in ['Value','Channels','Witness','Counting','Formula','Three','Verdict']:
    code=pathlib.Path(path+'.lean').read_text()
    assert not re.search(r'\b(sorry|axiom|admit|native_decide|unsafe)\b',code)
    decl+=re.findall(r'^theorem (\w+)',code,re.M)
assert len(decl)==len(set(decl))==49
pathlib.Path('Audit.lean').write_text('import Verdict\nopen TMI.Value\n'+''.join('#print axioms '+n+'\n' for n in decl))
PY
{
lean --version
for f in TMI/ActivationRelicTwoAxisTime TMI/ObservableDifference TMI/FutureQuestions TMI/LateConcept TMI/SelfDistinction TMI/Continuation Value Channels Witness Counting Formula Three Verdict Audit; do
  echo "Checking $f"
  lean -DwarningAsError=true -o "$f.olean" "$f.lean" || exit 1
done
} > verification.log 2>&1
python3 - <<'PY'
import re,pathlib
if not __debug__: raise RuntimeError("Enable Python assertions")
log=pathlib.Path('verification.log').read_text()
names=re.findall(r'#print axioms (\w+)',pathlib.Path('Audit.lean').read_text())
assert len(names)==49
assert not re.search('sorryAx|warning:|error:|failed',log)
for n in names:
    line=next(l for l in log.splitlines() if l.startswith("'TMI.Value.") and "."+n+"' " in l)
    if 'does not depend on any axioms' not in line:
        ax=re.search(r'axioms: \[(.*?)\]',line).group(1).split(', ')
        assert set(ax)<={'propext','Quot.sound','Classical.choice'},line
print("Lean + audit PASS",len(names))
PY
