#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Restore the unmodified paper, W18-R, R9 and notice-bearing W17 tree."""
import argparse, subprocess, sys, zipfile, stat
from pathlib import Path, PurePosixPath
sys.dont_write_bytecode=True
from verify_release import ROOT, verify, safe, require

def extract(archive, dest):
    dest.mkdir(parents=True,exist_ok=False)
    with zipfile.ZipFile(archive) as z:
        for i in z.infolist():
            require(safe(i.filename) and not stat.S_ISLNK(i.external_attr>>16),'unsafe archive member')
            if i.is_dir(): continue
            p=dest/i.filename
            p.parent.mkdir(parents=True,exist_ok=True)
            p.write_bytes(z.read(i))
            mode=(i.external_attr>>16)&0o777
            p.chmod(mode if mode else 0o644)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('directory',type=Path)
    args=ap.parse_args()
    d=args.directory.resolve()
    require(not d.exists(),'destination must be new')
    require(ROOT not in d.parents and d!=ROOT,'restore outside distribution directory')
    verify()
    d.mkdir(parents=True)
    for pattern,name in [('archives/*Final_Manuscript*.zip','paper'),('archives/*W18R_Publication*.zip','W18-R'),('archives/*W18R9_Final*.zip','R9')]:
        p=list(ROOT.glob(pattern));require(len(p)==1,pattern)
        extract(p[0],d/name)
    subprocess.run([sys.executable,'-B',str(d/'W18-R'/'restore.py'),str(d/'W17')],check=True)
    print('Restored W17 source tree:',d/'W17')
    print('Read W17/QUICKSTART.md, W18-R/QUICKSTART.md and R9/REPRODUCIBILITY.md.')
if __name__=='__main__': main()
