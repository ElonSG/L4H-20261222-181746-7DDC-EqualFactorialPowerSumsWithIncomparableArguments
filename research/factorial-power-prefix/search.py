from itertools import combinations
from math import factorial
from time import monotonic

start=monotonic()

def incomparable(a,b):
    return a != b and a%b and b%a

def admissible(terms):
    return all(incomparable(a,b) for (a,_),(b,_) in combinations(terms,2))

def witness(left,right):
    assert admissible(left+right)
    assert sum(factorial(a)**e for a,e in left)==sum(factorial(a)**e for a,e in right)
    print("WITNESS",left,right,flush=True)
    raise SystemExit(0)

def terms(max_index,max_power,max_bits):
    result=[]
    for a in range(2,max_index+1):
        f=factorial(a)
        value=1
        for e in range(1,max_power+1):
            value*=f
            if value.bit_length()>max_bits:
                break
            result.append((value,(a,e)))
    return result

def collisions(max_index,max_power,max_bits,triples=False):
    ts=terms(max_index,max_power,max_bits)
    singles={}
    for value,t in ts:
        for u in singles.get(value,[]):
            if admissible([t,u]):
                witness([t],[u])
        singles.setdefault(value,[]).append(t)
    pairs={}
    count=0
    for (x,t),(y,u) in combinations(ts,2):
        if not incomparable(t[0],u[0]):
            continue
        count+=1
        v=x+y
        for s in singles.get(v,[]):
            if admissible([t,u,s]):
                witness([t,u],[s])
        if v in pairs:
            for left in pairs[v]:
                if admissible([t,u,*left]):
                    witness([t,u],list(left))
        pairs.setdefault(v,[]).append((t,u))
    print("pair search",max_index,max_power,max_bits,"powers",len(ts),"pairs",count,flush=True)
    if not triples:return
    triple_count=0
    for (x,t),(y,u),(z,w) in combinations(ts,3):
        if not admissible([t,u,w]):
            continue
        triple_count+=1
        v=x+y+z
        for s in singles.get(v,[]):
            if admissible([t,u,w,s]):
                witness([t,u,w],[s])
        for left in pairs.get(v,[]):
            if admissible([t,u,w,*left]):
                witness([t,u,w],list(left))
    print("triple search",max_index,max_power,max_bits,"triples",triple_count,flush=True)

def balanced(max_index,max_exp,max_steps):
    tested=0
    longest=0
    for a in range(2,max_index+1):
        f=factorial(a)
        value=1
        for e in range(2,max_exp+1):
            value*=f
            # Factor a! from all terms with larger indices and exponent one.
            if value%(a+1):
                continue
            tested+=1
            remainder=value//(a+1)
            left=[(a,e)]
            right=[]
            used=[a]
            for b in range(a+1,a+max_steps+1):
                if remainder==0:
                    if right:witness(left,right)
                    break
                modulus=b+1
                r=remainder%modulus
                digit=0 if r==0 else 1 if r==1 else -1 if r==modulus-1 else None
                if digit is None:
                    break
                if digit:
                    if not all(incomparable(b,u) for u in used):
                        break
                    used.append(b)
                    (right if digit==1 else left).append((b,1))
                remainder=(remainder-digit)//modulus
                longest=max(longest,b-a)
                if remainder==0 and right:witness(left,right)
    print("balanced factorial quotient search",max_index,max_exp,max_steps,"initial divisibility passes",tested,"longest partial expansion",longest,flush=True)

collisions(42,35,1500)
collisions(22,15,850,triples=True)
balanced(1000,20,100)
print("no witness in these explicit search classes","seconds",round(monotonic()-start,3))
