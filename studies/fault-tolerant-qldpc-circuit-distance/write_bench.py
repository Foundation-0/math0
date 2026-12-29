"""Render the checked trial receipts as a complete table and two rate curves."""
import json
from math import log10
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'results/benchmarks'
CODES = ('144-12-12','144-18-10','132-2-14','150-30-11','160-32-10')
NAMES = ['[['+s.replace('-',',')+']]' for s in CODES]
U = (1,2,3,5)
COLORS = ('#182a41','#00759b','#157050','#b94e00','#96346c')
ROWS = {(i,u): json.loads((OUT/f'{slug}_{u}.json').read_bytes())
        for i,slug in enumerate(CODES) for u in U}


def render_plot():
    svg = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1340 678" width="1340" height="678" role="img" aria-labelledby="title desc">',
           '<title id="title">Single-cycle logical errors per million</title>',
           '<desc id="desc">Points and Wilson intervals for five CSS schedules, comparing block failure with an equivalent rate per logical qubit. All numeric data are in the companion table.</desc>',
           '<rect width="1340" height="678" fill="white"/>',
           '<g font-family="DejaVu Sans,sans-serif" fill="#182a41">']
    def text(x,y,s,size=16,color='#182a41',weight=400,anchor='start'):
        svg.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" font-weight="{weight}" text-anchor="{anchor}">{s}</text>')
    def line(x,y,X,Y,color,width=1,extra=''):
        svg.append(f'<path d="M{x:.2f} {y:.2f} L{X:.2f} {Y:.2f}" stroke="{color}" stroke-width="{width}" {extra}/>')
    def marker(x,y,i):
        forms = ['<circle r="5.1"/>','<path d="M0 -6.6 L6.6 0 L0 6.6 L-6.6 0 Z"/>',
                 '<path d="M0 -6.1 L6 4.8 L-6 4.8 Z"/>',
                 '<rect x="-5" y="-5" width="10" height="10"/>',
                 '<path d="M0 6.4 L-6 -4.6 L6 -4.6 Z"/>']
        svg.append(f'<g transform="translate({x:.2f} {y:.2f})" stroke="white" stroke-width="1.15" fill="{COLORS[i]}">{forms[i]}</g>')
    text(34,35,'One noisy cycle',25,weight=700)
    text(1308,35,'131,072 trials per code and physical error probability',17,anchor='end')
    for i,name in enumerate(NAMES):
        x = 60+i*254
        line(x,74,x+30,74,COLORS[i],2.5)
        marker(x+15,74,i)
        text(x+40,80,name+('  N0' if i==0 else ''),17,COLORS[i],600)
    def panel(left,title,key,interval,lower,upper):
        x0,x1 = left,left+545
        top,bottom = 143,520
        text(x0,122,title,20,weight=700)
        def Y(v):
            return bottom-(log10(v)-lower)*(bottom-top)/(upper-lower)
        def X(u):
            return x0+46+(u-1)*113
        for e in range(int(lower),int(upper)+1):
            y = Y(10**e)
            line(x0,y,x1,y,'#d4dde4')
            text(x0-13,round(y+5,1),format(10**e,','),15,anchor='end')
        for u in U:
            x = X(u)
            line(x,top,x,bottom,'#dde4e9',1,'stroke-dasharray="3 4"')
            text(x,581,str(u),17,anchor='middle')
        line(x0,bottom,x1,bottom,'#9baebd',1.25)
        text(x0-13,546,'0',15,anchor='end')
        line(x0,541,x1,541,'#e0e6ec')
        text(x0+273,610,'Physical error probability  (× 10⁻³)',17,anchor='middle')
        for i,color in enumerate(COLORS):
            previous = None
            pts = []
            for u in U:
                row = ROWS[i,u]
                v = row[key]*1e6
                a,b = [x*1e6 for x in row[interval]]
                x = X(u)+(i-2)*12
                y = Y(v) if v else 541
                lo = Y(a) if a else y
                hi = Y(b)
                pts.append((x,y,lo,hi))
                if previous and v:
                    line(*previous,x,y,color,2.3)
                previous = (x,y) if v else None
            for x,y,lo,hi in pts:
                line(x,lo,x,hi,color,1.55)
                line(x-4,lo,x+4,lo,color,1.55)
                line(x-4,hi,x+4,hi,color,1.55)
                marker(x,y,i)
    panel(96,'Block failures per million','block','wilson95',-0.15,4.62)
    panel(751,'Equivalent errors per million logical qubits','normalized','normalized95',-1.58,3)
    text(670,650,'Vertical bars show pointwise 95% Wilson intervals. Log scales have a separate zero row. Horizontal offsets separate codes.',16,'#405569',anchor='middle')
    svg += ['</g>','</svg>']
    (OUT/'curves.svg').write_text('\n'.join(svg)+'\n')


def render_table():
    def ppm(x):
        y = 1e6*x
        if not y:
            return '0'
        digits = max(0,3-int(log10(y)//1))
        return f'{y:,.{digits}f}'
    def cell(row,key,interval):
        a,b = row[interval]
        return f"{ppm(row[key])} [{ppm(a)}, {ppm(b)}]"
    cases = sum(len(r['audit']) for r in ROWS.values())
    lines = ['# Single-cycle memory results',
             '',
             'The [registered protocol](BENCHMARK.md) fixes one noisy cycle, an ideal closing syndrome, joint depolarizing faults, layered min-sum BP and order-zero OSD. All five codes used the same decoder settings. Every cell contains 131,072 shots. The full experiment contains 2,621,440 shots.',
             '',
             '![Logical errors with Wilson intervals](results/benchmarks/curves.svg)',
             '',
             '## Rates and uncertainty',
             '',
             'Rates are in parts per million. Brackets give pointwise 95% Wilson intervals. The equivalent rate applies $g(f)=1-(1-f)^{1/k}$ to the block fraction and both endpoints. It summarizes the block rate under an equal, independent logical-qubit interpretation. Correlated logical errors can produce different marginal rates.',
             '',
             '| Code | Physical p | Failed blocks | Block ppm [95% CI] | Equivalent ppm [95% CI] |',
             '|---|---:|---:|---:|---:|']
    for u in U:
        for i,name in enumerate(NAMES):
            r=ROWS[i,u]
            tag='N1' if i else 'N0'
            lines.append(f"| {tag} `{name}` | {u/1000:.3f} | {r['fail']:,} | {cell(r,'block','wilson95')} | {cell(r,'normalized','normalized95')} |")
    lines += ['','## Comparisons with the control','',
              '* At 0.001 the control and the two largest blocks each failed once. The two remaining codes had zero observed failures. All intervals overlap. The normalized point estimates are lower than the control for all four candidates, with too few failures to resolve a ranking.',
              '* At 0.002 and 0.003 the 132-qubit code had zero observed failures. Its block interval at 0.003 still overlaps the control. The other three candidates have higher point estimates in both metrics at both settings.',
              '* At 0.005 the 132-qubit code failed once against 106 failures for the control. Its equivalent rate was 3.815 ppm against 67.42 ppm, with only two encoded qubits. The 144-qubit candidate encoded 18 qubits against 12. It failed 351 times and had 2.21 times the equivalent rate. The 150- and 160-qubit codes had higher rates in both metrics despite the normalization.',
              '',
              'These are descriptive comparisons. The intervals have no multiple-comparison adjustment. A single noisy cycle with an ideal boundary does not establish a long-memory threshold or an asymptotic slope.',
              '',
              '## Sampling and decoder audit','',
              'The [receipts](results/benchmarks/) store each seed, input digests, detector column counts, location and hit counts, sector failures, simultaneous failures, fallback counts and numerical interval endpoints. In each three-entry array for sites and hits, the order is preparation plus measurement, idle, then CNOT. Each two-entry array uses the X-error sector followed by the Z-error sector.',
              '',
              f'The independent [replay](audit_decoder.py) checked {cases} distinct shots in both sectors. It regenerated the first four random shots per cell, and checked the recorded faults for the first fallback and first failure in each sector whenever observed. It propagated observables backward, combined channel marginals as exact fractions and repeated decoding with reversed pivot order. The [receipt checker](check_bench.py) verifies interval endpoints by bracketing both roots of the Wilson score polynomial with rational arithmetic at absolute tolerance $10^{{-15}}$. This sample audit does not regenerate every random trial.',
              '',
              'Reproduce all samples with `python3 -I -B run_bench.py` using a C++17 compiler. Then run `python3 -I -B write_bench.py` to check the results and rebuild the figure and table. Sampling uses CPU only with `CUDA_VISIBLE_DEVICES=""`.']
    (ROOT/'BENCHMARK_RESULTS.md').write_text('\n'.join(lines)+'\n')


if __name__=='__main__':
    run_path(str(ROOT/'check_bench.py'))['verify_bench']()
    render_plot()
    render_table()
