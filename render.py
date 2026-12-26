"""Rebuild the English preprint. One Markdown page per explicit page break."""
from pathlib import Path
import os, re
from xml.sax.saxutils import escape
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph

os.chdir(Path(__file__).resolve().parent)
root=Path(os.environ.get('OD_FONT_DIR','/System/Library/Fonts/Supplemental'))
for name,src in [('G','Georgia'),('GB','Georgia Bold'),('GI','Georgia Italic'),
                 ('S','Arial'),('SB','Arial Bold'),('U','Arial Unicode')]:
    fm.registerFont(TTFont(name,str(root/(src+'.ttf'))))
fm.registerFontFamily('G',normal='G',bold='GB',italic='GI',boldItalic='GB')
src=Path('PREPRINT.md').read_text()
pages=src.split('<!-- page -->')
assert len(pages)==8
out=Path('OD-02-4-preprint.pdf')
# Date of the preprint version. Stabilize the creation time and document ID.
os.environ["SOURCE_DATE_EPOCH"]="1798243200"
cc_url="https://creativecommons.org/licenses/by/4.0/"
assert f'[CC BY 4.0]({cc_url})' in src
c=Canvas(str(out.with_suffix('.tmp.pdf')),pagesize=(595,842),lang='en-US')
c.setTitle(src.splitlines()[0][2:])
c.setSubject(src.splitlines()[1][3:])
c.setCreator('Observable Difference • OD-02.4 • Preprint v6')
c.setAuthor(src.splitlines()[3].strip('*'))
c.setKeywords('observation partitions, viability, Boolean certificates, incomplete data, Lean 4')
green='#006653';ink='#172F31';pale='#E9F5F0';muted='#405F5C'
left=51; width=493; right=left+width
def txt(x,y,t,size=10,font='S',color=ink,align='left'):
    w=fm.stringWidth(t,font,size)
    x-={'left':0,'center':w/2,'right':w}[align]
    assert x>=left-1 and x+w<=right+1,(x,x+w,t)
    assert all(ord(i) in fm.getFont(font).face.charWidths for i in t),t
    c.setFillColor(HexColor(color));c.setFont(font,size);c.drawString(x,y,t)
def box(x,y,w,h,col):
    c.setFillColor(HexColor(col));c.rect(x,y,w,h,stroke=0,fill=1)
def typeset(t):
    t=escape(t)
    t=re.sub(r'`([^`]+)`',r'<font name="SB" size="10">\1</font>',t)
    # Keep short expressions and theorem numbers on the same line.
    t=t.replace(" ∎",chr(160)+"∎")
    for expr in ['6 × 36 + 108 + 48 = 372','18 × 1 × 2 × 3 = 108','6 × 2³ = 48','3 × 2 × 3 = 18',
                 '1 × 2 × 3 = 6','6 × 3 = 18','3⁹ = 19,683','n + m','(g(a), a)','(x, f(r(x)))','(f, D, g)',
                 'F(T) = W(r, T) ∧ ¬W(p, T)','U ∧ ¬V','E &gt; 0','E = 0','G(x, a) = c · T(x, a)',
                 'T(x, a) = 1','T(x, a) = 0','G(x, a) ≥ c','r(x) = r(y)','p(x) = p(y)','L⁻ ≤ T ≤ L⁺',
                 'max(0, E + G(x, a) − c)','X ⊕ A','a = f(r(x))','T(f) ≤ T','F(T) = 1','m &gt; 0',
                 '2 × 2','2 × 3','2 × 4','3 × 2','3 × 3','4 × 2','f(r(x)) ≠ a','(B, 3)','(A, 3)',
                 'bash verify.sh','node check-ui.js']:
        t=t.replace(expr,expr.replace(' ',chr(160)))
    t=re.sub(r'([WG]\([^,()]+,) ',r'\1'+chr(160),t)
    t=re.sub(r'\b(Theorem|Lemma|Appendix|Section) (?=[0-9A]\b)',r'\1'+chr(160),t)
    t=re.sub(r'\*\*(.*?)\*\*',r'<b>\1</b>',t)
    t=re.sub(r'\*(.*?)\*',r'<i>\1</i>',t)
    t=re.sub(r'\[([^]]+)\]\((https?://[^)]+)\)',r'<a href="\2" color="#006654"><u>\1</u></a>',t)
    t=re.sub(r'(?<!^)(?<!\w)\[(\d)\]',r'<a href="#ref-\1" color="#006654">[\1]</a>',t)
    t=re.sub(r'([∧⊕∎⁻⁺])' ,r'<font name="U">\1</font>',t)
    return t.replace('m^k','m<super>k</super>').replace('2^u','2<super>u</super>')
def para(t,size,lead,gap):
    global y
    p=Paragraph(typeset(t),ParagraphStyle('p',fontName='G',fontSize=size,leading=lead,textColor=HexColor(ink),splitLongWords=False))
    h=p.wrap(width,950)[1]
    if re.match(r'^\[\d\]',t): c.bookmarkHorizontalAbsolute('ref-'+t[1],y+5)
    y-=h;p.drawOn(c,left,y);y-=gap
def table(t):
    global y
    rows=[[v.strip() for v in row.strip('|').split('|')] for row in t.splitlines()]
    rows.pop(1)
    widths={1:[115,126,126,126],3:[352,141],5:[135,142,111,105]}[page]
    for j,row in enumerate(rows):
        h=23 if page==5 else 25
        y-=h;box(left,y,width,h,green if j==0 else pale if j%2 else '#F4F8F7')
        for i,v in enumerate(row):
            l=left+sum(widths[:i])
            f='SB' if j==0 or page==5 and j==4 else 'S'
            sz=9.6 if page==5 else 10
            assert fm.stringWidth(v,f,sz)<widths[i]-9,v
            a='left' if i==0 and page!=5 else 'center'
            txt(l+(10 if a=='left' else widths[i]/2),y+7.7,v,sz,f,'#ffffff' if j==0 else ink,a)
    y-=11
def formula(t):
    global y
    assert t==r'$$N = \sum_{f:R\to A}\sum_{D\in P}\prod_{a\in A}\left|\{x\in D : f(r(x))\ne a\}\right|.$$',t
    y-=67; box(left,y,width,67,pale);box(left,y,2,67,green)
    txt(105,y+29,'N =',16,'GI',green)
    for x,op,lower in [(176,'∑','f : R → A'),(235,'∑','D ∈ P'),(289,'∏','a ∈ A')]:
        txt(x,y+29,op,23,'U',green,'center')
        txt(x,y+10,lower,10.6,'U',green,'center')
    txt(322,y+29,'|{x ∈ D : f(r(x)) ≠ a}|.',16,'U',green)
    y-=11

for page,content in enumerate(pages,1):
    box(left,787,width,1,green)
    txt(left,800,'OBSERVABLE DIFFERENCE    /    OD-02.4',9,'SB',green)
    txt(right,800,'PREPRINT    /    26 DEC 2026',9,'SB',green,'right')
    y=769
    size,lead,gap=[(10.5,14.4,7),(10.9,15.5,9),(10.9,15.4,9),(10.9,15.8,9),
                   (10.6,15.1,8),(11.1,16.3,11),(11.1,16.3,11),(10.8,15.8,12)][page-1]
    if page==1:
        title,byline,status,content=content.split('\n\n',3)
        title,sub=title.splitlines()
        assert title[2:]=='When does a distinction matter for survival?'
        txt(left,741,'When does a distinction',30,'G')
        txt(left,706,'matter for survival?',30,'G')
        txt(left,678,sub[3:],15,'S',green)
        txt(left,652,byline.strip('*'),12,'GB')
        doi_url=re.search(r'\[DOI [^\]]+\]\((https://doi.org/[^)]+)\)',status).group(1)
        doi_label='DOI '+doi_url.split('doi.org/',1)[1]
        txt(right,652,doi_label,10,'SB',green,'right')
        c.linkURL(doi_url,(right-fm.stringWidth(doi_label,'SB',10),649,right,663),relative=0,thickness=0)
        y=638
    for a in content.strip().split('\n\n'):
        if a.startswith('**Use of AI.**'):
            note=Paragraph(typeset(a),ParagraphStyle('note',fontName='G',fontSize=9.9,leading=13.4,textColor=HexColor(ink)))
            h=note.wrap(width-24,120)[1]
            y-=h+16
            box(left,y,width,h+16,pale)
            box(left,y,2,h+16,green)
            note.drawOn(c,left+12,y+8)
            y-=4
        elif a.startswith('### '):
            y-=20
            txt(left,y,a[4:],16,'GB',green)
            key=f'section-{page}-{round(y)}'
            c.bookmarkHorizontalAbsolute(key,y+25)
            c.addOutlineEntry(a[4:],key,0)
            y-=12
        elif a.startswith('|'):table(a)
        elif a.startswith('$$'):formula(a)
        else:para(a,size,lead,gap)
    print(page,round(y,1))
    assert y>60, (page,y)
    box(left,50,width,0.6,'#a8bdb5')
    txt(left,32,'© 2026 Aleksey Salkutsan',9,'S',muted)
    txt(169,32,'CC BY 4.0',9,'SB',green)
    c.linkURL(cc_url,(167,29,218,42),relative=0,thickness=0)
    txt(224,32,'/    Preprint v6    /    Not peer reviewed',9,'S',muted)
    txt(right,32,f'{page}  /  {len(pages)}',9,'SB',green,'right')
    c.showPage()
c.save()
out.with_suffix('.tmp.pdf').replace(out)
