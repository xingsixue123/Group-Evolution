import sys
blk, out = sys.argv[1], sys.argv[2]
src = open('/app/initial_program.py').read()
a = src.index('# EVOLVE-BLOCK-START') + len('# EVOLVE-BLOCK-START\n')
b = src.index('# EVOLVE-BLOCK-END')
open(out, 'w').write(src[:a] + '\n' + open(blk).read().strip('\n') + '\n\n' + src[b:])
