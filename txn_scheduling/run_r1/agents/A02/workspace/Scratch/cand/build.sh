#!/bin/bash
# build.sh block.py out.py [rate]
python3 - "$@" <<'PY'
import sys
blk=open(sys.argv[1]).read()
if len(sys.argv)>3: blk=blk.replace('_RATE = 0.22','_RATE = '+sys.argv[3])
d='/workspace/Scratch/cand/'
open(sys.argv[2],'w').write(open(d+'head.txt').read()+blk.rstrip('\n')+'\n\n'+open(d+'tail.txt').read())
PY
