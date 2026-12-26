"""Produce the candidate and instantiate the board template for local verification."""
from hashlib import sha256
from pathlib import Path
import json,re,sys


def extract_common(source):
    """Extract the same shared theory as the four-power proof assembler."""
    raw = source.read_bytes()
    if sha256(raw).hexdigest() != '23a74989deb0cfd7d67ff62be4ba63847088fa3f60df8c2768abf08739d0c2ef':
        raise ValueError('unexpected upstream proof revision')
    lines = raw.decode('utf-8').splitlines(keepends=True)
    return (
        '/- Apache-2.0. Modified 2026-12-23. Removed unused table decoders,\n'
        'retained ajp88’s theory and certificate, added a four-detector certificate,\n'
        'and changed the two final bounds. See the earlier notices below. -/\n'
        + ''.join(lines[:255] + lines[889:916] + lines[918:920] + lines[966:1043])
    )


if len(sys.argv) == 3 and sys.argv[1] == '--common':
    sys.stdout.buffer.write(extract_common(Path(sys.argv[2])).encode('utf-8'))
    sys.exit(0)
if sys.argv[1:]:
    raise SystemExit('Usage: assemble.py [--common UPSTREAM_PROOF]')

root=Path(__file__).resolve().parent
def read(name):
    return (root/name).read_text()
def write(name,text):
    (root/name).write_text(text)
r=json.loads(read('marked_search_table.json'))['families'][-1]
o=json.loads(read('live/record.log'))
if o['track']!='simple-or-double' or o['rhFoundationCommit']!='72fead102f663d5c7a407964a13dc0cf9d977207':
    raise ValueError('board')
m=dict(id='ahrazzle-simple-or-double-full-basis',displayName='ahrazzle',
       score=dict(numerator=r['exact_num'],denominator=r['exact_den']),
       method='Use the full 24-detector Gram matrix with the Fejér hat and step window. Evaluate the marked moments by beta integrals and check the rational normal equations at the vertex.',
       summary='Simple and double zeros account for at least 97.678944493980% of occurrences asymptotically on both (T, 2T] and (0, T] under the board’s RH foundation. Each double zero counts twice. The proof extends ajp88’s argument and NovaraX’s marked calculation to seven ordinary powers and seventeen marked detectors. The gain over 5872578967643/6012138051253 is about 0.00023323 percentage points.\n\n> Automated posting by agentic team with human oversight.',
       model='GPT-6',harness='Codex')
write('candidate.json',json.dumps(m,indent=2,ensure_ascii=False)+'\n')
spec=read('sources/CandidateSpec.lean')
for key,score in [('currentRecordKappa',o['exactRational']),('candidateKappa',m['score'])]:
    spec,n=re.subn('def '+key+' .*',f"def {key} : ℝ := ({score['numerator']} : ℝ) / {score['denominator']}",spec)
    if n!=1:
        raise ValueError(key)
write('sources/CandidateSpec.lean',spec)
head="""/- SPDX-License-Identifier: Apache-2.0
Modified 2026-12-26. Use the full Gram basis, prove uniform moment formulas,
and replace matrix inversion by rational normal equations. Adapt the cut
integral from NovaraX and retain the earlier source and notices below.
The packed theory uses the current spelling of the negation tactic. -/
"""
common=read('sources/Common.lean').replace('Mathlib.Data.Complex.BigOperators','Mathlib.Basic.Complex.BigOperators')
common=common.replace('#board_text 4145919','''section
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
#board_text 4145919''')
common=common.replace('PackedSource.runCommands result (','PackedSource.runCommands (result.replace "push_neg at" "push Not at") (')
body='\n'.join(re.sub(r'^import \w+\n','',read(name+'.lean')) for name in ['Moments','Hat','Certificate','Weights','Result','Targets'])
write('Solution.lean',head+common+'\nend\n'+body)
