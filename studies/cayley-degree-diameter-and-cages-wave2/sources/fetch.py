import datetime, subprocess, re, html, json, hashlib
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
base='combinatoricswiki.org/wiki/The_Degree_Diameter_Problem_for_'
titles=['Vertex_Symmetric_Digraphs','Cayley_Graphs','Vertex_Symmetric_Graphs','General_Graphs','General_Digraphs','Vertex_Transitive_Graphs']
urls={t:'http://'+base+t for t in titles}
urls['secure']='https://'+base+titles[0]
urls['updates']='https://quantavane.com/achievements/vertex-symmetric-digraphs/'
Path('.work').mkdir(exist_ok=True)
def fetch(k):
    url=urls[k]
    path=Path('.work',k+'.html')
    f=subprocess.run(['curl','-sSL','--max-time','40','--retry','1','-o',str(path),'-w','%{http_code} %{url_effective}',url],capture_output=True)
    now=datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds')
    data=path.read_bytes() if f.returncode==0 else b''
    info=dict(url=url,utc=now,code=f.stdout.decode().split()[0],status=f.returncode,sha256=hashlib.sha256(data).hexdigest() if data else None)
    tables=[]
    for table in re.findall('<table.*?</table>',data.decode('utf8','replace'),re.I|re.S):
        rows=[]
        for tr in re.findall('<tr.*?</tr>',table,re.I|re.S):
            row=[' '.join(html.unescape(re.sub('<[^>]*>',' ',c)).split()) for c in re.findall('<t[dh][^>]*>(.*?)</t[dh]>',tr,re.I|re.S)]
            if row: rows.append(row)
        if len(rows)>2:tables.append(rows)
    info['tables']=tables
    print(k,len(data),info['code'],f.stderr[:160],len(tables),flush=True)
    return k,info
with ThreadPoolExecutor(8) as pool:
    out=dict(pool.map(fetch,urls))
Path('sources/tables.json').write_text(json.dumps(out,ensure_ascii=False,indent=1)+'\n')
