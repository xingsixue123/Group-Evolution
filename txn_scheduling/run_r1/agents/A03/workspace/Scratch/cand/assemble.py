import sys
block=open(sys.argv[1]).read()
src=open('/app/initial_program.py').read()
a=src.index('# EVOLVE-BLOCK-START')+len('# EVOLVE-BLOCK-START\n')
b=src.index('# EVOLVE-BLOCK-END')
open(sys.argv[2],'w').write(src[:a]+'\n'+block+'\n'+src[b:])
