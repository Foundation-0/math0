from pathlib import Path
import json
root=Path(__file__).resolve().parent
row=json.loads((root/'marked_search_table.json').read_text())['families'][-1]
s=row['exact_num']+'/'+row['exact_den']
out='def t0 : ℚ := '+row['t']+'\ndef score : ℚ := '+s+'\n'
out+='def coeff : Array ℚ := #[\n  '+',\n  '.join(row['weights'])+']\n'
out+='def weights (k : Fin 24) := coeff[k.val]!\n'
(root/'Weights.lean').write_text(out)
