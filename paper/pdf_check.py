"""Optional QA. Requires PyMuPDF. Rasterizes every page at 144 dpi and records ink bounds."""
import fitz, re, hashlib, pathlib
p=pathlib.Path(__file__).resolve().parent
def require(b,msg):
    if not b:raise SystemExit(msg)
for f in ['manuscript','supplementary_material']:
    source=(p/(f+'.tex')).read_text()
    refs=set(re.findall(r'\\(?:eqref|ref|pageref)\{(.*?)\}',source))
    labels=re.findall(r'\\label\{(.*?)\}',source)
    require(len(labels)==len(set(labels)) and not refs-set(labels),'missing or duplicate target')
    print(f, len(labels),'distinct labels and',len(refs),'distinct referenced labels')
    if f=='manuscript':
        bib=(p/'references.bib').read_text()
        keys=re.findall(r'^@\w+\{([^,]+),',bib,re.M)
        cites={k for x in re.findall(r'\\cite(?:\[[^\]]*\])?\{([^}]+)\}',source) for k in x.split(',')}
        rendered=re.findall(r'\\bibitem\{(.*?)\}',(p/'manuscript.bbl').read_text())
        require(sorted(keys)==sorted(cites)==sorted(rendered),str((keys,cites,rendered)))
        print(len(keys),'keys',sorted(keys))
    for ext in ('.tex','.pdf'):
        print(hashlib.sha256((p/(f+ext)).read_bytes()).hexdigest(),f+ext)
    doc=fitz.open(p/(f+'.pdf'))
    seen=set()
    for i,page in enumerate(doc,1):
        content=page.get_text()
        require(len(content.strip())>100 and '??' not in content and '\ufffd' not in content,str((f,i,'extraction')))
        require(content.rstrip().endswith(str(i)),str((i,'page counter')))
        for font in page.get_fonts():seen.add(font[0])
        px=page.get_pixmap(dpi=144,colorspace=fitz.csGRAY,alpha=False)
        pixels=px.samples
        rows=[pixels[i:i+px.width] for i in range(0,len(pixels),px.width)]
        y=[j for j,row in enumerate(rows) if row.strip(b'\xff')]
        x0=min(len(row)-len(row.lstrip(b'\xff')) for row in rows)
        x1=min(len(row)-len(row.rstrip(b'\xff')) for row in rows)
        edge=[x0, y[0], x1,len(rows)-1-y[-1]]
        require(min(edge)>40,str((i,edge)))
        require(all(0<=l['page']<len(doc) for l in page.get_links() if l.get('kind')==fitz.LINK_GOTO),str(i))
        print('%02d'%i,'nonblank chars',len(content.strip()),'ink clearance LTRB pixels',*edge)
    require(all(doc.extract_font(f)[3] for f in seen),'unembedded font')
    print(len(doc),'pages',len(seen),'embedded font resources')
