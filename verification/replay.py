"""Independent exact checker. Python 3.10+, standard library only, no external solver.
Does not import the generator. Integral bitsets, no floats. Rejects -O.
For each unrooted binary phylogenetic shape T with unlabelled leaves, the certificate
gives a 4-colouring of the internal edges of T, yielding explicit character partitions.
"""
from math import comb
from pathlib import Path
from itertools import combinations
from hashlib import sha256
from functools import cache
import sys, time, lzma, io
if not __debug__:
    raise SystemExit('This verifier requires asserts; do not use python -O.')

@cache
def B(n):
    # number of rooted, non-plane, full binary trees with n (unlabelled) leaves
    if n==1:return 1
    return sum(B(i)*B(n-i) if 2*i<n else comb(B(i)+1,2) for i in range(1,n//2+1))

def count_shapes(n):
    # dissymmetry: U = vertex-rooted + unoriented-edge-rooted - oriented-edge-rooted.
    # Root at leaf: B(n-1). Root at interior vertex: unordered triple of B branches.
    v=B(n-1)
    for i in range(1,n//3+1):
        for j in range(i,(n-i)//2+1):
            k=n-i-j
            if i==k:v+=comb(B(i)+2,3)
            elif i==j:v+=comb(B(i)+1,2)*B(k)
            elif j==k:v+=B(i)*comb(B(j)+1,2)
            else:v+=B(i)*B(j)*B(k)
    return v+B(n)-sum(B(i)*B(n-i) for i in range(1,n))

def canonical(adj):
    # AHU centre via peeling leaves; order by length then nested canonical strings.
    degree=list(map(len,adj)); tips=[i for i,d in enumerate(degree) if d==1]
    remaining=len(adj)
    while remaining>2:
        remaining-=len(tips)
        new=[]
        for u in tips:
            degree[u]=0
            for v in adj[u]:
                if degree[v]>0:
                    degree[v]-=1
                    if degree[v]==1:new.append(v)
        tips=new
    assert len(tips)==remaining and 1<=remaining<=2
    def code(u,parent):
        return '('+''.join(sorted(code(v,u) for v in adj[u] if v!=parent))+')'
    if remaining==1:return code(tips[0],-1)
    a,b=tips;assert b in adj[a]
    return '/'.join(sorted([code(a,b),code(b,a)]))

def decode(s,w,n):
    tokens=iter(s);edges=iter(w)
    adj=[];colour={};taxa=[];inside=[]
    def visit(char,parent):
        v=len(adj);adj.append([])
        if parent!=-1:
            adj[parent].append(v);adj[v].append(parent)
            if char=='(':
                c=int(next(edges));assert 0<=c<=3
            else:c=-1
            colour[parent,v]=colour[v,parent]=c
        if char=='x':taxa.append(v)
        else:
            assert char=='('
            inside.append(v)
            for _ in range(3 if parent==-1 else 2):visit(next(tokens),v)
            assert next(tokens)==')'
    assert s.startswith('(')
    visit(next(tokens),-1)
    assert not list(tokens) and not list(edges)
    assert len(taxa)==n and len(inside)==n-2 and len(w)==n-3
    for u in inside:
        edgecols=[colour[u,v] for v in adj[u] if colour[u,v]>=0]
        assert len(edgecols)==len(set(edgecols))
    return adj,colour,taxa,inside

def states_of(adj,colour,taxa):
    # Components computed by deleting each colour in turn in the full tree.
    K=[[] for _ in adj]; groups=[];blocks=[]
    for col in range(4):
        group=[];unseen=set(range(len(adj)))
        while unseen:
            initial=min(unseen);unseen.remove(initial);todo=[initial]
            state=len(blocks);group.append(state)
            for u in todo:
                K[u].append(state)
                for v in adj[u]:
                    if v in unseen and colour[u,v]!=col:
                        unseen.remove(v);todo.append(v)
            block=tuple(i+1 for i,v in enumerate(taxa) if v in todo)
            assert len(block)>=2
            blocks.append(block)
        assert 2<=len(group)<=6
        groups.append(group)
    assert len(blocks)==len(taxa)+1
    return K,groups,blocks

def replay(s,w,n,show=False):
    adj,colour,taxa,inside=decode(s,w,n)
    K,groups,blocks=states_of(adj,colour,taxa)
    if show:
        print('Shape:',s,'\nInternal-edge colours:',w)
        for j,g in enumerate(groups):print('Character',j,':',[blocks[i] for i in g])
    # Closure by all disjoint state pairs, not relying on intended tree adjacency.
    H=[0]*len(blocks)
    for u in taxa:
        bits=sum(1<<s for s in K[u])
        for a in K[u]:H[a]|=bits
    forbidden=[(a,b) for g in groups for a,b in combinations(g,2)]
    changes=0
    while True:
        before=changes
        for a,b in forbidden:
            common=H[a]&H[b]
            while common and common&(common-1):
                first=common&-common;common-=first;i=first.bit_length()-1
                if H[i]&common!=common:
                    new=common & ~H[i];H[i]|=common
                    while new:
                        bit=new&-new;new-=bit;H[bit.bit_length()-1]|=first;changes+=1
        if before==changes:break
    assert all((H[a]>>b)&1==0 for a,b in forbidden)
    for u in inside:
        target=sum(1<<a for a in K[u])
        assert all(H[a]&target==target for a in K[u])
    return canonical(adj),changes

def verify(n):
    raw=lzma.decompress(Path(__file__).with_name(str(n)+'.txt.xz').read_bytes())
    start=time.perf_counter()
    expected=count_shapes(n);seen=set();total=0
    with io.StringIO(raw.decode('ascii')) as lines:
        for line in lines:
            s,w=line.split()
            key,c=replay(s,w,n)
            assert key not in seen
            seen.add(key);total+=c
    assert len(seen)==expected
    print(f'n={n} shapes={len(seen)} expected={expected} forced_pairs={total} sha256={sha256(raw).hexdigest()} PASS ({time.perf_counter()-start:.2f}s)',flush=True)

if __name__=='__main__':
    if len(sys.argv)==3 and sys.argv[1]=='--example':
        n=int(sys.argv[2]);s,w=lzma.decompress(Path(__file__).with_name(str(n)+'.txt.xz').read_bytes()).decode('ascii').splitlines()[-1].split()
        replay(s,w,n,True)
    else:
        for n in map(int,sys.argv[1:] or range(19,24)):verify(n)
