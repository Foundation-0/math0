"""Read the two ranked tables in the supplied snapshot. Output TSV on stdout."""
from pathlib import Path
import re
import sys

root = Path(sys.argv[1])
tables = root.joinpath("README.md").read_text().split('## Results\n', 1)[1].split('## Checking a proof')[0]
records = []
for section in tables.split('| Problem | Lean verification status | Problem | Lean verification status |')[1:]:
    split = [[], []]
    for line in section.splitlines():
        if not line.startswith('| **'):
            continue
        pairs = re.findall(r'\*\*(\d+)\.\*\* \[(.*?)\]\((results/[^)]+)\) \| ([^|]+?) \|', line)
        if len(pairs) != line.count('](results/'):
            raise ValueError(line)
        for index, data in enumerate(pairs):
            if not root.joinpath(data[2]).is_dir():
                raise ValueError(data[2])
            split[index].append(data)
    records += split[0]+split[1]
if len(records) != 343 or len({x[2] for x in records}) != 343:
    raise ValueError(len(records))
print('index', 'rank', 'ranked entry', 'path', 'Lean badge', sep='\t')
for i, row in enumerate(records, 1):
    print(i, *row, sep='\t')

# An optional second output lists every directory, including scoped partial work.
if len(sys.argv) == 3:
    document = (root/'CONTENTS.md').read_text()
    by_path = {data[2].rstrip('/'): i for i, data in enumerate(records, 1)}
    paths = sorted(root.glob('results/*/README.md'))
    if len(paths) != 564:
        raise ValueError('unexpected results directory count')
    with Path(sys.argv[2]).open('w') as out:
        print('path','ranked index or dash','catalogue line','first section','title',sep='\t',file=out)
        for path in paths:
            directory = str(path.parent.relative_to(root))
            match = re.search(r'\(' + re.escape(directory) + r'[/)]',document)
            if not match:
                raise ValueError(directory)
            before = document[:match.start()]
            section = before.rsplit('\n## ',1)[-1].splitlines()[0]
            line = before.count('\n')+1
            headings = re.findall('^# (.+)$',path.read_text(),re.M)
            title = headings[0] if headings else directory.split('/')[-1]
            print(directory,by_path.get(directory,'-'),line,section,title,sep='\t',file=out)
