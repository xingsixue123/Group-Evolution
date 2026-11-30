import sys, collections, json
sys.path.insert(0, '/app')
import workloads as W
d = list(json.loads(W.WORKLOAD_3).values())
pairs = collections.Counter()
for s in d:
    ops = s.split(); pairs[(ops[0], ops[-1])] += 1
print(len(pairs), 'distinct (read,write) pairs')
lo = sum(c for (r, wr), c in pairs.items() if int(r[2:]) <= 5 and int(wr[2:]) > 5)
hi = sum(c for (r, wr), c in pairs.items() if int(r[2:]) > 5 and int(wr[2:]) <= 5)
print('read<=5 write>5:', lo, ' read>5 write<=5:', hi, ' other:', 100 - lo - hi)
print(sorted(pairs.items()))
# per-key: writers by kind
