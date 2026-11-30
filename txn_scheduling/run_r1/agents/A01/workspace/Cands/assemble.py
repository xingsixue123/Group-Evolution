import sys
src=open('/opt/app-pristine/initial_program.py').read()
block=open(sys.argv[1]).read()
a=src.index('# EVOLVE-BLOCK-START\n')+len('# EVOLVE-BLOCK-START\n')
b=src.index('# EVOLVE-BLOCK-END')
out=src[:a]+'\n'+block.rstrip('\n')+'\n\n'+src[b:]
open(sys.argv[2],'w').write(out)
