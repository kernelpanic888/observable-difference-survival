"""Validate the v6 reading copy and its links against the source and census."""
from pathlib import Path
import re, json, os
from pypdf import PdfReader
import pdfplumber
if not __debug__:
    raise RuntimeError("Enable Python assertions")
os.chdir(Path(__file__).resolve().parent)
source=Path('PREPRINT.md').read_text()
doc='OD-02-4-preprint.pdf'
reader=PdfReader(doc)
assert len(reader.pages)==8 and reader.metadata.title==source.splitlines()[0][2:]
assert reader.metadata.author=='Aleksey Salkutsan' and reader.metadata.subject==source.splitlines()[1][3:]
note=next(line for line in source.splitlines() if line.startswith('**Use of AI.**')).replace('**','')
first=' '.join(reader.pages[0].extract_text().split())
assert note in first and first.index('Aleksey Salkutsan') < first.index(note)<first.index('Abstract')
assert [dest.title for dest in reader.outline]==re.findall(r'^### (.+)$',source,re.M)
links=set()
targets=set()
for p in reader.pages:
    for ref in p.get('/Annots',[]):
        a=ref.get_object()
        if '/Dest' in a:
            assert a['/Dest'][0].idnum==reader.pages[-1].indirect_reference.idnum
            targets.add(a['/Dest'][3])
        else:
            links.add(a['/A']['/URI'])
assert len(targets)==6
cc_url='https://creativecommons.org/licenses/by/4.0/'
assert links==set(re.findall(r'\]\((https?://[^)]+)\)',source))
references=set(re.findall(r'\]\((https?://[^)]+)\)',source.split('### References')[1].split('### Code')[0]))
assert len(references)==6 and all(l.startswith('https://doi.org/') for l in references)
doi_url=re.search(r'\[DOI [^\]]+\]\((https://doi.org/[^)]+)\)',source).group(1)
doi=doi_url.split('doi.org/',1)[1]
assert doi_url in links and doi in first and doi_url not in references
assert all(doi_url in Path(p).read_text() for p in ['README.md','CITATION.cff','citation.bib'])
assert cc_url in links and '© 2026 Aleksey Salkutsan' in first and 'CC BY 4.0' in first
for p in reader.pages:
    assert cc_url in {a.get_object().get('/A',{}).get('/URI') for a in p.get('/Annots',[])}
text=' '.join(' '.join(p.extract_text().split()) for p in reader.pages)
assert not any(c in text for c in ('\ufffd','\x00','□'))
for v in ['3⁹','19,683','137,781','4,092','61,481','72,208','372','1,350','1,674','696','n + m','∑','∏','∈','≠','→','∧','¬','⊕','≥','≤','L⁺','L⁻','count_formula','total_372','ambiguous_exact','Theorem A','Theorem 3','Theorem 2','Lemma 1','T(f) ≤ T','at least one completion','Not peer reviewed']:
    assert v in text,v
census=json.loads(Path('census.json').read_text())
assert census['checks']==sum(census['results'].values())==137781==7*3**9
assert census['results']==dict(certain=4092,excluded=61481,ambiguous=72208)
assert json.loads(Path('compression.json').read_text())=={'6':372,'7':1350,'8':1674,'9':696}
counts=json.loads(Path('counts.json').read_text())
assert counts['3x3']['minimal']==372==6*36+108+48 and sum(x['pairs'] for x in counts.values())==62
with pdfplumber.open(doc) as pdf:
    for i,p in enumerate(pdf.pages,1):
        assert min(c['x0'] for c in p.chars)>=50 and max(c['x1'] for c in p.chars)<=546,(i,'horizontal margins')
        assert not any(55<c['top']<60 or 780<c['bottom']<800 for c in p.chars),(i,'vertical margins')
        assert not any('(cid:' in c['text'] for c in p.chars)
print('PDF PASS: 8 pages, byline, disclosure, 6 citation targets and DOIs, outlines, counts, math, margins.')
