#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the distribution and all unmodified historical archive manifests offline."""
import csv, hashlib, sys, zipfile
from pathlib import Path, PurePosixPath
ROOT=Path(__file__).resolve().parent.parent

def require(ok,message):
    if not ok: raise SystemExit('FAIL: '+str(message))
def digest(data): return hashlib.sha256(data).hexdigest()
def digest_file(path):
    with path.open('rb') as f: return hashlib.file_digest(f,'sha256').hexdigest()
def safe(name):
    p=PurePosixPath(name)
    return bool(name) and not p.is_absolute() and '..' not in p.parts and '\\' not in name

def entries(data):
    rows=[s.split('  ',1) for s in data.decode('utf-8').splitlines() if s.strip()]
    require(all(len(x)==2 for x in rows),'malformed manifest')
    names=[n for h,n in rows]
    require(len(set(names))==len(names),'duplicate manifest path')
    require(all(safe(n) and len(h)==64 for h,n in rows),'unsafe or malformed manifest row')
    return {n:h for h,n in rows}

def check_zip(path):
    with zipfile.ZipFile(path) as z:
        names=[i.filename for i in z.infolist() if not i.is_dir()]
        require(len(names)==len(set(names)) and all(safe(n) for n in names),path.name+' path inventory')
        require(z.testzip() is None,path.name+' CRC')
        records=entries(z.read('SHA256SUMS'))
        require(set(names)==set(records)|{'SHA256SUMS'},path.name+' exact inventory')
        for n,h in records.items(): require(digest(z.read(n))==h,path.name+': '+n)
        print(f'{path.name}: {len(records)} internal SHA-256 checks PASS')
        return set(names)

def verify():
    records=entries((ROOT/'SHA256SUMS').read_bytes())
    actual={p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*') if p.is_file() and '.git' not in p.relative_to(ROOT).parts and '__pycache__' not in p.relative_to(ROOT).parts}
    require(actual==set(records)|{'SHA256SUMS'},'unexpected or missing distribution file')
    for n,h in records.items():
        p=ROOT/n
        require(not p.is_symlink() and digest_file(p)==h,n)
    print(f'Distribution: {len(records)} SHA-256 checks PASS')
    with (ROOT/'archives/ARCHIVES.tsv').open(newline='',encoding='utf-8') as f:
        archives=list(csv.DictReader(f,delimiter='\t'))
    require(len(archives)==3 and len({r['archive'] for r in archives})==3,'archive inventory')
    for r in archives:
        p=ROOT/'archives'/r['archive']
        require(p.stat().st_size==int(r['bytes']) and digest_file(p)==r['sha256'],p.name+' archive identity')
        check_zip(p)
    paper=next(ROOT.glob('archives/*Final_Manuscript*.zip'))
    with zipfile.ZipFile(paper) as z:
        for n in z.namelist():
            if not n.endswith('/'): require((ROOT/'paper'/n).read_bytes()==z.read(n),'paper copy '+n)
    print('Unchanged paper copies and three frozen archive identities PASS')
    print('PASS — package integrity only; no fresh Lean or independent kernel run.')
if __name__=='__main__': verify()
