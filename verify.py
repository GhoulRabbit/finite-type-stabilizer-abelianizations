"""Direct finite permutation group checks, independent of the transfer algorithm.
No dependencies outside Python >=3.10 standard library.
"""
from itertools import product

def check(test):
    if not test:
        raise ArithmeticError("finite check failed")

def mul(a,b):
    return tuple(a[x] for x in b)

def inv(a):
    return tuple(a.index(i) for i in range(len(a)))

def conj(a,b):
    return mul(mul(a,b),inv(a))

def comm(a,b):
    return mul(conj(a,b),inv(b))

def closure(identity,generators):
    found={identity}
    visit=[identity]
    while visit:
        x=visit.pop()
        for g in generators:
            y=mul(g,x)
            if y not in found:
                visit.append(y)
                found.add(y)
    return frozenset(found)

def join(bit,l,r):
    width=len(l)
    return tuple(i+bit*width for i in l)+tuple(i+(1-bit)*width for i in r)

def root(p):
    return int(p[0]>=len(p)//2)

id4=tuple(range(4))
p2={rootbit:tuple((i+rootbit)%2 for i in range(2)) for rootbit in (0,1)}
patterns={bits:join(bits[0],p2[bits[1]],p2[bits[2]]) for bits in product(range(2),repeat=3)}

def subgroups():
    start=frozenset([id4])
    allgroups={start}
    queue=[start]
    while queue:
        U=queue.pop()
        for g in patterns.values():
            if g in U:
                continue
            V=closure(id4,list(U)+[g])
            if V not in allgroups:
                allgroups.add(V)
                queue.append(V)
    return allgroups

def realizable(P):
    valid=set(P)
    while True:
        roots=set(map(root,valid))
        new={g for (x,y,z),g in patterns.items() if g in valid and y in roots and z in roots}
        if new==valid:
            break
        valid=new
    return {x for x,g in patterns.items() if g in valid}

def build(tables,n):
    H=[p2[b] for b in sorted({x for x,_,_ in tables})]
    for j in range(n):
        yield H
        if j==n-1:
            break
        H=[join(x,l,r) for x,l,r in product(range(2),H,H)
           if (x,root(l),root(r)) in tables]

def lg(n):
    check(n>0 and n&(n-1)==0)
    return n.bit_length()-1

def stats(H):
    """Return log2 order of abelianization, its 2-rank and exponent."""
    identity=tuple(range(len(H[0])))
    generated={identity}
    gens=[]
    for g in H:
        if g not in generated:
            gens.append(g)
            generated=closure(identity,gens)
    check(len(generated)==len(H))
    C={comm(g,h) for g,h in product(gens,repeat=2)}
    pending=list(C)
    while pending:
        x=pending.pop()
        for y in gens:
            t=conj(y,x)
            if t not in C:
                C.add(t)
                pending.append(t)
    D=closure(identity,C)
    frattini=closure(identity,C|{mul(g,g) for g in gens})
    exponent=1
    for g in gens:
        t,e=g,1
        while t not in D:
            e*=2
            t=mul(t,t)
        exponent=max(exponent,e)
    return lg(len(H)//len(D)),lg(len(H)//len(frattini)),exponent

def compare():
    groups=subgroups()
    check(len(groups)==10)
    tested,formulas=0,0
    for U in sorted(groups,key=lambda P:(len(P),sorted(P))):
        P=realizable(U)
        data=[[],[]]
        binary=all((x^y^z)==0 for x,y,z in P) and len(P)==4
        for n,H in enumerate(build(P,4),1):
            result=[stats(H),stats([u for u in H if not root(u)])]
            for b,row in enumerate(result):
                data[b].append(row)
                check(row[2]<=4)
                tested+=1
            if binary and n>=3:
                check(result[0]==(n,n-1,4))
                check(result[1]==(2*n-3,2*n-4,4))
        for b in range(2):
            # If the root has both actions, G has a single orbit and K has two.
            moving=b==0 and any(x for x,y,z in P)
            for column in range(2):
                # I_1=0. For C2 coefficients a nonzero I_2 is possible
                # exactly for a cyclic root-swapping lift of order four
                # with no root-swapping involution.
                delayed=column==1 and binary
                for n in range(3+delayed,5):
                    observed=data[b][n-1][column]-data[b][n-2][column]
                    expected=0
                    for child in ([0] if moving else [0,1]):
                        j=0 if any(w[0]==0 and w[1+child] for w in P) else 1
                        expected+=data[j][n-2][column]-data[j][n-3][column]
                    check(expected==observed)
                    formulas+=1
    return len(groups),tested,formulas

if __name__=="__main__":
    g,t,f=compare()
    print("Binary depth-two pattern subgroups:",g)
    print("Finite abelianizations computed directly:",t)
    print("Character-layer recurrence comparisons:",f)
    print("Cyclic depth-two pattern, G and K through depth four: passed")
    print("All finite checks passed.")
