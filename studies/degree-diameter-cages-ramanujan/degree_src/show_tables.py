"""Read live reference tables. Optional research aid, requires network."""
from concurrent.futures import ThreadPoolExecutor
import re
import subprocess
import html

BASE = 'http://combinatoricswiki.org/wiki/The_Degree_Diameter_Problem_for_'
URLS = [BASE+x for x in ('General_Graphs','Cayley_Graphs','Vertex_Transitive_Graphs','Bipartite_Graphs','General_Digraphs','Vertex_Symmetric_Digraphs')]
URLS += ['https://web.mat.upc.edu/francesc.comellas/delta-d/table_degree_diameter.html']
def show(url):
    page = subprocess.check_output(['curl','-sSL','--fail',url]).decode('utf8','replace')
    lines = [url]
    for table in re.findall('<table.*?</table>', page, re.S|re.I):
        rows = re.findall('<tr.*?</tr>', table,re.S|re.I)
        if len(rows)<6:continue
        for row in rows:
            stripped = re.sub('<[^>]*>', ' ', row)
            lines.append(' '.join(html.unescape(stripped).split())[:180])
        break
    return '\n'.join(lines)
if __name__ == '__main__':
    with ThreadPoolExecutor(max_workers=5) as pool:
        for out in pool.map(show,URLS): print(out)
