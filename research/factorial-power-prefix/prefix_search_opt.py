from math import factorial
from time import monotonic
import sys

N = int(sys.argv[1]) if len(sys.argv)>1 else 40
E = int(sys.argv[2]) if len(sys.argv)>2 else 12
L = int(sys.argv[3]) if len(sys.argv)>3 else 8
BUDGET = int(sys.argv[4]) if len(sys.argv)>4 else 3000000
facts=[factorial(n) for n in range(N+2)]
powers={n:[facts[n]**e for e in range(E+1)] for n in range(2,N+1)}
lookup={n:{value:e for e,value in enumerate(values) if e>0} for n,values in powers.items()}
start=monotonic()
nodes=0
branches=0
last_checks=0
roots=0
longest=0
budget_hit=False

def compare_free(a,b):
    return a%b and b%a

def assert_witness(terms):
    assert sum(s*powers[a][e] for a,e,s in terms)==0
    assert all(compare_free(terms[i][0],terms[j][0]) for i in range(len(terms)) for j in range(i))
    assert {s for _,_,s in terms}=={-1,1}
    print("WITNESS",terms,flush=True)
    raise SystemExit(0)

def search(total,last,terms):
    global nodes,branches,last_checks,longest,budget_hit
    nodes+=1
    longest=max(longest,len(terms))
    if nodes>BUDGET:
        budget_hit=True
        return
    if total==0:
        assert_witness(terms)
    if len(terms)==L:
        return
    for b in range(last+1,N+1):
        if total%facts[b]:
            # Subsequent factorials are multiples of this one.
            break
        if not all(compare_free(a,b) for a,_,_ in terms):
            continue
        if len(terms)+1==L:
            last_checks+=1
            e=lookup[b].get(abs(total))
            if e is not None:
                assert_witness(terms+[(b,e,-1 if total>0 else 1)])
            continue
        quotient=total//facts[b]
        for e in range(1,E+1):
            unit=powers[b][e-1]
            for sign in (-1,1):
                branches+=1
                q=quotient+sign*unit
                if q==0:
                    assert_witness(terms+[(b,e,sign)])
                if len(terms)+1<L and b<N and q%(b+1)==0:
                    search(q*facts[b],b,terms+[(b,e,sign)])
                    if budget_hit:return

for a in range(2,N+1):
    for e in range(2,E+1):
        roots+=1
        search(powers[a][e],a,[(a,e,1)])
        if budget_hit:break
    if budget_hit:break
print("max_index",N,"max_exp",E,"max_terms",L,"roots",roots,
      "states",nodes,"tested_branches",branches,"last_index_checks",last_checks,"longest",longest,
      "completed",not budget_hit,"seconds",round(monotonic()-start,3),flush=True)
