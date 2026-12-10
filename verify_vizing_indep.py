#!/usr/bin/env python3
"""Exact certificate and critical-graph tests for the independence bound. Python 3, standard library only."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import ceil

# Graph6 and independence numbers from Le Chen's published non-overfull census.
# https://github.com/chenle02/edge-3-critical-graphs-data/tree/master/docs/assets/data
CENSUS = (
    ('HCOf@pS', 4),
    ('J?`@E_[KbO?', 5),
    ('J?`D@bOF@K?', 5),
    ('L??ED?WS`gH_IO', 6),
    ('L?AA@AWw@KBGE_', 6),
    ('L?AA@AWeBG?wK_', 6),
    ('L?AA@ASq?sDG[?', 5),
    ('L?AA@ASeBO@WK_', 5),
    ('L?AAD?op?w@WCg', 6),
    ('L?AAD?Ws?kDGI_', 6),
    ('L?AAD?WKIg@oGo', 5),
    ('L?AA@_ghECB_QO', 5),
    ('L?AA@_ggQcB_q?', 6),
    ('L?AA@_gcQH@oK_', 6),
    ('L?AA@_gaOwKOP_', 6),
    ('L?AA@_gIU_AoR?', 6),
    ('L?`@?aGq@g?wCg', 5),
    ('U???C@?G?_@?@??_[?Aa?aG?GW?_g?M???b?G__?', 10),
    ('W????A?O@?A?A?@??OEA?k??Og?OoA?K?HA?@g?@?B??Og?', 11),
    ('W????A?O@?A?A?@??OEA?k??Og?OoA?K?HA?@c??AB??Og?', 11),
    ('W????A?O@?A?A?@??OEA?k??OWAP???[?HA?H_???J??QG?', 10),
    ('W????A?O@?A?A?@??OEA?k??OWAP???[?HA?@g??AB??QG?', 10),
    ('W????A?O@?A?A?@??OEA?WGAOO?oO?AW?_E?B_???F??WG?', 11),
    ('W????A?O@?A?A?@??OEA?WGAOO?oO@?K?HA?@g???b??WG?', 11),
    ('W????A?O@?A?A?@??OEA?WGAOO?oO@?K?HA?@a???J??WG?', 11),
    ('W????A?O@?A?A?@??OCB?w??oO?q?A?S?@E?B_???J??SG?', 10),
    ('W????A?O@?A?A?@??OCB?w??`OAo??OW?@E?@__?_B??PG?', 11),
)


def edge(i,j):
    return (min(i,j), max(i,j))


def graph6(s):
    n=ord(s[0])-63
    bits=[(ord(c)-63)>>k & 1 for c in s[1:] for k in range(5,-1,-1)]
    pairs=[(i,j) for j in range(n) for i in range(j)]
    return n, {e for e,b in zip(pairs,bits) if b}


def neighbors(n, edges):
    a=[set() for _ in range(n)]
    for x,y in edges:
        assert 0<=x<y<n
        a[x].add(y)
        a[y].add(x)
    return a


def maximum_sets(adj):
    masks=[sum(1<<v for v in nbr) for nbr in adj]
    @lru_cache(None)
    def solve(mask):
        if not mask:
            return (0,)
        vs=[i for i in range(len(adj)) if mask>>i & 1]
        v=max(vs,key=lambda i: bin(mask & masks[i]).count('1'))
        if not mask & masks[v]:
            return (mask,)
        rest=mask^(1<<v)
        left=solve(rest)
        right=tuple(x|(1<<v) for x in solve(rest & ~masks[v]))
        ls,rs=bin(left[0]).count('1'),bin(right[0]).count('1')
        if ls==rs:
            return left+right
        return left if ls>rs else right
    return [{i for i in range(len(adj)) if m>>i & 1}
            for m in solve((1<<len(adj))-1)]


def coloring(n,edges,D):
    """Exhaust all legal branches with a smallest-domain edge. Colors are zero based."""
    es=sorted(edges)
    if len(es)>D*(n//2):
        return None
    used=[0]*n
    colors=[-1]*len(es)
    full=(1<<D)-1
    def extend(todo):
        if not todo:
            return True
        best=None
        for i in todo:
            x,y=es[i]
            avail=full & ~(used[x]|used[y])
            count=bin(avail).count('1')
            if count==0:
                return False
            if best is None or count<best[0]:
                best=(count,i,avail)
        _,i,avail=best
        x,y=es[i]
        rem=[j for j in todo if j!=i]
        global_used=0
        for mask in used:
            global_used|=mask
        fresh=avail & ~global_used
        avail=(avail & global_used)|(fresh & -fresh)
        while avail:
            bit=avail & -avail
            avail^=bit
            used[x]|=bit
            used[y]|=bit
            colors[i]=bit.bit_length()-1
            if extend(rem):
                return True
            used[x]^=bit
            used[y]^=bit
            colors[i]=-1
        return False
    return dict(zip(es,colors)) if extend(list(range(len(es)))) else None


def split_bipartite(D):
    E={(i,D+j) for i in range(D) for j in range(D)}-{(0,D)}
    return 2*D+1,E|{(0,2*D),(D,2*D)}


def split_coloring(D,deleted):
    """Factor K_D,D cyclically. Swap on one component of two matchings."""
    n,E=split_bipartite(D)
    new=n-1
    i,j=deleted
    rows=list(range(D))
    cols=list(range(D))
    if new not in deleted:
        j-=D
        if i:
            rows[i],rows[1]=rows[1],rows[i]
        if j:
            pos=D-1 if i else 1
            cols[j],cols[pos]=cols[pos],cols[j]
    col={(i,D+j):(rows[i]+cols[j])%D for i in range(D) for j in range(D)}
    del col[(0,D)]
    if new in deleted:
        col[next(iter({(0,new),(D,new)}-{deleted}))]=0
        return col
    assert col.pop(deleted) in (0,1)
    two=neighbors(n,{e for e,c in col.items() if c in (0,1)})
    seen={0}
    stack=[0]
    while stack:
        for v in two[stack.pop()]-seen:
            seen.add(v)
            stack.append(v)
    assert D not in seen
    for e in col:
        if e[0] in seen and col[e] in (0,1):
            col[e]^=1
    col[0,new]=1
    col[D,new]=0
    return col



def split_vertex(D,a):
    # Replace row zero of K_D,D by adjacent vertices 0 and 2D.
    def left(i,j):
        return 2*D if i==0 and j>=a else i
    E={edge(left(i,j),D+j) for i in range(D) for j in range(D)}
    return 2*D+1,E|{(0,2*D)}


def vertex_split_coloring(D,a,deleted):
    new=2*D
    rows=list(range(D))
    cols=list(range(D))
    ordinary=any(1<=v<D for v in deleted)
    if ordinary:
        i,j=deleted
        j-=D
        other=next(t for t in range(D) if (j<a)!=(t<a))
        rows[i],rows[1]=rows[1],rows[i]
        order=[j,other]+[t for t in range(D) if t not in (j,other)]
        cols=[order.index(t) for t in range(D)]
    colors={}
    for i in range(D):
        for j in range(D):
            e=edge(new if i==0 and j>=a else i,D+j)
            colors[e]=(rows[i]+cols[j])%D
    if deleted==(0,new):
        return colors
    old=colors.pop(deleted)
    if not ordinary:
        colors[0,new]=old
        return colors
    assert old==1
    # The root is the split vertex currently incident with color zero.
    root=0 if any(0 in e and c==0 for e,c in colors.items()) else new
    adj=neighbors(2*D+1,{e for e,c in colors.items() if c in (0,1)})
    seen={root}
    stack=[root]
    while stack:
        for v in adj[stack.pop()]-seen:
            seen.add(v)
            stack.append(v)
    assert (new if root==0 else 0) not in seen
    for e,c in colors.items():
        if c in (0,1) and e[0] in seen:
            colors[e]=1-c
    colors[0,new]=0
    return colors


def delete_vertex(n,E,v):
    return n-1,{(x-int(x>v),y-int(y>v)) for x,y in E if v not in (x,y)}


def subdivided_clique(D):
    assert D%2==1
    E=set(combinations(range(D+1),2))-{(0,D)}
    return D+2,E|{(0,D+1),(D,D+1)}


def clique_split_coloring(D,deleted):
    # The round-robin 1-factorization has a Hamilton cycle in colors 0,1.
    new=D+1
    original=set(combinations(range(D+1),2))
    def factor(e):
        u,v=e
        return u if v==D else (u+v)*((D+1)//2)%D
    perm={0:0,D:D}
    if new not in deleted:
        u,v=deleted
        if u==0:
            perm[v]=2
        elif v==D:
            perm[u]=1
        else:
            perm[u],perm[v]=1,D-1
    rest=sorted(set(range(D+1))-set(perm.values()))
    for i,z in zip(sorted(set(range(D+1))-set(perm)),rest):
        perm[i]=z
    colors={e:factor(edge(perm[e[0]],perm[e[1]])) for e in original-{(0,D)}}
    if new in deleted:
        colors[next(iter({(0,new),(D,new)}-{deleted}))]=0
        return colors
    assert colors.pop(deleted) in (0,1)
    two=neighbors(D+2,{e for e,c in colors.items() if c<=1})
    stack=[0];seen={0}
    while stack:
        for w in two[stack.pop()]-seen:
            seen.add(w)
            stack.append(w)
    assert D not in seen
    for e,c in colors.items():
        if c<=1 and e[0] in seen:
            colors[e]=1-c
    colors[0,new]=1
    colors[D,new]=0
    return colors

def cycle(n):
    return {edge(i,(i+1)%n) for i in range(n)}


def meredith(n,E,v,D):
    a=neighbors(n,E)
    old=sorted(set(range(n))-{v})
    ren={x:i for i,x in enumerate(old)}
    start=n-1
    result={edge(ren[x],ren[y]) for x,y in E if v not in (x,y)}
    result.update((start+i,start+D+j) for i in range(D) for j in range(D-1))
    result.update(edge(ren[u],start+i) for i,u in enumerate(sorted(a[v])))
    return n+2*D-2,result


def hajos(petersen_star):
    n,E=petersen_star
    a=neighbors(n,E)
    x=next(i for i in range(n) if len(a[i])==2)
    y=min(a[x])
    # Identify degree 2 in the first copy with degree 3 in the second.
    ids={i:(x if i==y else n+i-int(i>y)) for i in range(n)}
    rem=E-{edge(x,y)}
    return 2*n-1,rem|{edge(ids[u],ids[v]) for u,v in rem}|{edge(y,ids[x])}


def suite():
    for n in (3,5,7,9):
        yield 'odd cycle '+str(n),n,cycle(n),True,n//2,None
    for s,alpha in CENSUS:
        n,E=graph6(s)
        yield 'census '+str(n),n,E,True,alpha,None
    p=graph6(CENSUS[0][0])
    for name,(n,E) in [('Meredith',meredith(*p,0,3)),('Hajos',hajos(p))]:
        yield name,n,E,True,None,None
    for D in (3,4,5,6,9,10,14,15,17,24,30,48):
        n,E=split_bipartite(D)
        yield 'subdivided K_D,D',n,E,True,D,D
    for D,a in [(4,2),(5,2),(6,3),(10,4),(14,7),(18,9),(19,5),(22,11),(48,4)]:
        n,E=split_vertex(D,a)
        yield 'vertex-split K_D,D',n,E,True,D,(D,a)
    for D in (9,15):
        n,E=subdivided_clique(D)
        yield 'subdivided even clique',n,E,True,2,'clique'
    for n,cut in [(5,0),(5,1),(7,0),(7,1),(7,2)]:
        E=set(combinations(range(n),2))-{(2*i,2*i+1) for i in range(cut)}
        yield 'odd clique minus matching',n,E,cut==(n-3)//2,None,None
    pentagon=cycle(5)
    petersen=pentagon|{edge(i+5,(i+2)%5+5) for i in range(5)}|{(i,i+5) for i in range(5)}
    yield 'Petersen',10,petersen,False,4,None
    # Standard 17-cycle labeling of the first Blanusa snark (SageMath smallgraphs).
    chords={(0,5),(1,17),(2,14),(3,8),(4,17),(6,11),(7,17),(9,13),(10,15),(12,16)}
    yield 'first Blanusa snark',18,cycle(17)|chords,False,None,None
    for v,critical in [(0,False),(1,True),(3,True),(17,True)]:
        n,E=delete_vertex(18,cycle(17)|chords,v)
        yield 'first Blanusa minus vertex '+str(v),n,E,critical,None,None
    # SageMath's second Blanusa graph, with (0,i)=i, (1,i)=8+i.
    second={edge(u,v) for u,v in [(16,0),(16,12),(16,17),(17,3),(17,9),
                                    (2,5),(6,4),(7,1),(15,10),(8,14),(11,13)]}
    for cyc in [range(5),range(8,13),(5,6,7,13,14,15)]:
        second.update(edge(cyc[i-1],v) for i,v in enumerate(cyc))
    yield 'second Blanusa snark',18,second,False,None,None


def check_degree_inputs(adj):
    D=max(map(len,adj))
    deg=list(map(len,adj))
    for x,N in enumerate(adj):
        k=deg[x]
        assert k>=2
        def sig(y,q):
            return sum(deg[z]>=q for z in adj[y]-{x})
        ordinary={y:sig(y,2*D-k-deg[y]+2) for y in N}
        for y in N:
            assert sig(y,D)>=D-k+1
            assert sum(ordinary[z]>=2*D-k-ordinary[y] for z in N-{y})>=D-ordinary[y]
            if k==2 and D>=9:
                for v in adj[y]-{x}:
                    two=set().union(*(adj[w] for w in adj[v]))
                    assert deg[v]==D and sum(deg[t]==2 for t in two)<=4
        # Integer and half-integer thresholds realize every distinct tested cutoff.
        for twice in range(D+1,2*D-k-3):
            count={y:sig(y,F(twice,2)) for y in N}
            for y in N:
                assert sum(count[z]>=2*D-k-count[y]-4 for z in N-{y})>=D-count[y]-2


def check_colored_branches(adj,e,col,present,missing):
    # Only inspect tips capable of violating the cited inequality. This avoids
    # enumerating vacuous high-degree branches of the dense stress examples.
    D=max(map(len,adj))
    degrees=list(map(len,adj))
    for a,b in (e,e[::-1]):
        U=missing[a]|missing[b]
        fork_tips={t for t in range(len(adj)) if t not in e
                   and degrees[a]+degrees[t]+3<=D}
        kite_tips={t for t in range(len(adj)) if t not in e and len(missing[t]&U)>=5}
        if len(fork_tips)<2 and len(kite_tips)<2:
            continue
        for v in adj[b]-{a}:
            if col[edge(b,v)] not in missing[a]:
                continue
            branches=[(s,t,col[edge(s,t)]) for s in adj[v]-{a,b}
                      if col[edge(v,s)] in U for t in adj[s]&fork_tips
                      if t not in (s,v) and col[edge(s,t)] in U]
            for (s,t,c),(u,w,h) in combinations(branches,2):
                if len({a,b,v,s,t,u,w})==7 and degrees[a]+degrees[t]+degrees[w]+1<=D:
                    assert c not in missing[w] or h not in missing[t]
            if len(kite_tips)<2:
                continue
            for mid in adj[a]&adj[v]-{b}:
                if col[edge(a,mid)] not in missing[b] or col[edge(mid,v)] not in U:
                    continue
                # In the first path, each following edge may use any earlier
                # missing color. In the second path, mid is also earlier.
                for s in adj[v]-{a,b,mid}:
                    if col[edge(v,s)] not in U:
                        continue
                    for t in adj[s]&kite_tips-{v,mid}:
                        c=col[edge(s,t)]
                        if c not in U|missing[v]:
                            continue
                        for u in adj[v]-{a,b,mid,s,t}:
                            if col[edge(v,u)] not in U|missing[mid]:
                                continue
                            w=present[u].get(c)
                            if w in kite_tips-{a,b,mid,v,s,t,u} and c in U|missing[mid]|missing[v]:
                                assert len(missing[t]&missing[w]&U)<=4


def check_deletion(adj,E,e,col,independent_sets,check_fans):
    n=len(adj)
    D=max(map(len,adj))
    assert col is not None and set(col)==E-{e}
    present=[{} for _ in adj]
    for (u,v),c in col.items():
        assert 0<=c<D and c not in present[u] and c not in present[v]
        present[u][c]=v
        present[v][c]=u
    missing=[set(range(D))-set(p) for p in present]
    for I in independent_sets:
        internal=Counter(c for (u,v),c in col.items() if u not in I and v not in I)
        for c in range(D):
            mi=sum(c in missing[v] for v in I)
            mw=sum(c in missing[v] for v in range(n) if v not in I)
            assert 2*len(I)-n==mi-mw-2*internal[c]
    for x,y in (e,e[::-1]):
        for d in (2,3,4,5):
            if D<(d+1)*(d+3) or len(adj[x])>d:
                continue
            for c in missing[x]:
                v=present[y][c]
                two=set().union(*(adj[u] for u in adj[v]))
                assert len(adj[v])>=D-d+2 and sum(len(adj[u])<=d for u in two)<=2*d*d-d-2
    if not check_fans:
        return
    check_colored_branches(adj,e,col,present,missing)
    for x,y in (e,e[::-1]):
        leaves={y}
        todo=[y]
        while todo:
            for c in missing[todo.pop()]:
                z=present[x].get(c)
                assert z is not None
                if z not in leaves:
                    leaves.add(z)
                    todo.append(z)
        used=set(missing[x])
        for z in leaves:
            assert not used & missing[z]
            used.update(missing[z])
        k=len(adj[x])
        for q in range(2,D-k+1):
            bad_y=missing[y]|{c for c,v in present[y].items() if len(adj[v])<q}
            good=bad_y & set(present[x])
            B=set(present[x])-good
            combined=set()
            for c in good:
                z=present[x][c]
                bad=missing[z]|{a for a,v in present[z].items() if len(adj[v])<q}
                assert (bad-{c})<=B and not combined & bad
                combined.update(bad)

# |I| / |V-I| in the main theorem, before converting to |I| / n.
RATIO = F(20371,14630)
TAIL = 320
PACK = F(5,2)


def price(T,k):
    return max(F(0),F(T-k,k))


def balanced_budget(D,rho):
    denominator=D-1-PACK*(2*rho-1)
    assert denominator>0
    s=max(F(0),PACK*((3-2*rho)*D-2)/denominator)
    T=D-s
    R=rho*T-D
    d2=max(F(0),T-2-2*R)
    assert 0<T<=D and R>0 and PACK*d2<=(D-1)*s and d2<D-1
    return T,R,d2


@lru_cache(None)
def reciprocal(k):
    ordinary=[]
    general=[]
    small=[]
    for u in range(1,k):
        ordinary.append(F(k,u)+u*max(0,F(1,k-u)-F(1,u)))
        general.append(F(k,u)+max(0,u-2)*max(0,F(1,k-u+4)-F(1,u)))
        a,z=divmod(k-1-u,u)
        small.append(max(F(k,u),F(k-u,u)+F(u-z,a+1)+F(z,a+2)))
    return F(k,k-1),min(ordinary),min(general),min(small)


def levels(D,k):
    v,w,g,b=reciprocal(k)
    rows=[(D,v),(D-k+2,w),(D-k,b)]
    q=F(2*D-k-4,2)
    if q>F(D,2):
        rows.append((ceil(q),g))
    return rows


def cutoff_certificate(D,rho,allow_five):
    T,R,d2=balanced_budget(D,rho)
    h=D
    while h>3 and (h-2)*price(T,h-1)<=R:
        h-=1
    assert all((j-1)*price(T,j)<=R for j in range(h,D+1))
    losses={k:F(0) for k in (3,4,5)}
    for k in range(3,h):
        receipts=[]
        for Q,eta in levels(D,k):
            if Q<h:
                continue
            b=price(T,Q)
            assert R>=(k-1)*b
            receipts.append(k*b+(R-(k-1)*b)*eta)
        deficit=max(F(0),T-k-max(receipts))
        if deficit and (k>5 or not allow_five):
            return None
        if k<=5:
            losses[k]=deficit
    extra=F(0)
    internal=d2/(D-1)
    worst=F(0)
    for d in (5,4,3):
        increment=max(0,losses[d]-worst)
        if increment:
            assert D>=(d+1)*(d+3)
            charge=increment/(D-d+1)
            extra+=charge*(2*d*d-d-2)*D/((D-d+2)*T)
            internal+=2*(d-1)*charge
            worst+=increment
    if internal>=2:
        return None
    if rho+extra>RATIO:
        return None
    return T,R,h,worst,rho+extra


def cap_accepts(D,k,T,R,C,larger):
    required=T-k
    basic=R/(k-1)
    if k*min(C,basic)>=required:
        return True

    def cost(Q):
        # All caps above Q are at most this value. At Q=k use the tested cap.
        return min(basic,C if Q==k else larger[Q])

    def single(Q):
        b=cost(Q)
        return [None]+[min(C,(R-(k-1-m)*b)/m) for m in range(1,k)]

    def types(general):
        for u in range(1,k):
            if general:
                yield u,min(u,k-u+4),max(0,u-2)
            else:
                yield u,min(u,k-u),u

    methods=[]
    if D-k+2>=k:
        methods.append((D-k+2,False))
    q=F(2*D-k-4,2)
    if q>F(D,2) and ceil(q)>=k:
        methods.append((ceil(q),True))
    for Q,kind in methods:
        p=single(Q)
        if all((k-a)*p[u]+a*p[j]>=required for u,j,a in types(kind)):
            return True

    if D-k>k:
        p=single(D-k)
        def low_ok(u):
            if k*p[u]>=required:
                return True
            drop=max([F(0)]+[(p[1]-p[i])/(i-1) for i in range(2,u+1)])
            return (k-u)*p[u]+u*p[1]-(k-1-u)*drop>=required
        if all(low_ok(u) for u in range(1,k)):
            return True

    if len(methods)<2:
        return False
    (q0,kind0),(q1,kind1)=sorted(methods)
    b0=C if q0==k else larger[q0]
    b1=C if q1==k else larger[q1]

    @lru_cache(None)
    def receive(i,j):
        i=min(i,j)
        single0=(R-(k-1-i)*b0)/i
        single1=(R-(k-1-j)*b1)/j
        joint=(R-(k-1-j)*b1-(j-i)*b0)/i
        return min(C,max(basic,single0,single1,joint))

    for u,i,a in types(kind0):
        for v,j,b in types(kind1):
            for both in {max(0,a+b-k),min(a,b)}:
                total=(both*receive(i,j)+(a-both)*receive(i,v)
                       +(b-both)*receive(u,j)+(k-a-b+both)*receive(u,v))
                if total<required:
                    return False
    return True


def cap_certificate(D):
    T,R,d2=balanced_budget(D,RATIO)
    caps={D:F(0),2:R}
    for k in range(D-1,2,-1):
        lower=max(caps[k+1],price(T,k))
        if cap_accepts(D,k,T,R,lower,caps):
            caps[k]=lower
            continue
        # Search supplies a witness only. Rechecking the final witness means no
        # assumption on the shape of the feasible set is required.
        first,last=ceil(256*lower),ceil(256*R)
        while first<last:
            mid=(first+last)//2
            if cap_accepts(D,k,T,R,min(R,F(mid,256)),caps):
                last=mid
            else:
                first=mid+1
        caps[k]=min(R,F(first,256))
        if not cap_accepts(D,k,T,R,caps[k],caps):
            return None
    assert all(R>=caps[k]>=caps[k+1]>=0 for k in range(2,D))
    assert all(cap_accepts(D,k,T,R,caps[k],caps) for k in range(3,D))
    return T,R,caps


def finite_proof():
    stats=Counter()
    rules={}
    for D in range(3,10):
        wood=F(3*D-2,5*D-2)
        assert wood<RATIO/(1+RATIO)
        stats['Woodall']+=1
    for D in range(10,TAIL):
        for rho,allow in [(RATIO,False),(F(139,100),True),(F(277,200),True),(F(69,50),True),(F(18,13),True)]:
            if allow and D<48:
                continue
            witness=cutoff_certificate(D,rho,allow)
            if witness is not None:
                T,R,h,z,ratio=witness
                stats['cutoff + packing through degree 5' if z else 'cutoff']+=1
                rules[D]=(T,R,{k:R if k<h else price(T,k) for k in range(2,D+1)},z)
                break
        else:
            witness=cap_certificate(D)
            assert witness is not None,('missing finite certificate',D)
            T,R,caps=witness
            rules[D]=(T,R,caps,F(0))
            stats['individual caps']+=1
    assert sum(stats.values())==TAIL-3
    return stats,rules


def check_tail():
    # The analytic proof reduces the infinite tail to these rational signs.
    D=TAIL
    r=F(5,13)
    assert reciprocal(3)[3]==reciprocal(4)[3]==reciprocal(5)[3]==F(5,2)
    assert 27*36 >= 4*5*(F(18,5)**3)  # 3*(36/20)^(1/3)-1 >= 13/5
    assert r*F(13,5)==1
    assert 1-r+F(1,D)<F(5,8) and r>F(3,8)
    assert 1-F(5,16)-F(2,D)>1-r+F(1,D)
    def leading(t):
        return 4*r-2+(3-2*r)*t-2*t*t
    slope=min(leading(F(3,8)),leading(F(5,8)))
    assert slope>0 and r*D*slope>8
    assert 16-8*r-6>0
    assert 3-5*F(5,D-5)>0
    assert (1-2*r)*D/(D-1)+8*(1-F(5,2)*r)*D/(D-4)<2
    bound=1+r+PACK*(1-2*r)/(D-1)+43*(1-F(5,2)*r)*D/((D-4)*(D-3))
    assert bound<RATIO
    # After clearing denominators, both sides are polynomials of degree at
    # most three in each variable. Four values in each coordinate certify the identity.
    for degree in (20,21,22,23):
        for k in (3,4,5,6):
            b=F(k+4,2*degree-k-4)
            diff=k+k*b+(r*degree-(k-1)*b)*F(2*k,k+4)-degree
            poly=(k*degree**2*leading(F(k,degree))-8*degree**2
                  +(16-8*r)*degree*k+16*degree-6*k*k+8*k)
            assert diff*(k+4)*(2*degree-k-4)==poly
    T,R,_=balanced_budget(18,RATIO)
    b=price(T,11)
    assert 10+10*b+(R-9*b)*F(10,7)==T
    return bound


def donor_payments(adj,I,R,caps):
    total={x:F(len(adj[x])) for x in I}
    for y,N in enumerate(adj):
        if y in I:
            continue
        recipients=sorted(N & I,key=lambda x:caps[len(adj[x])])
        budget=R
        for i,x in enumerate(recipients):
            amount=min(caps[len(adj[x])],budget/(len(recipients)-i))
            total[x]+=amount
            budget-=amount
        assert budget>=0
    return total


def check_packing(adj,I,D):
    W=set(range(len(adj)))-I
    eW=sum(len(adj[v]&W) for v in W)//2
    assert eW>0
    for x in I:
        assert eW>=D-len(adj[x])+1
    if D==3:
        i2=sum(len(adj[x])==2 for x in I)
        w2=sum(len(adj[x])==2 for x in W)
        assert 3*(len(I)-len(W))==i2-w2-2*eW
        assert len(I)<=len(W) or i2-w2>=(7 if len(adj)%2 else 10)
    if D>=9:
        tiny={x for x in I if len(adj[x])==2}
        for v in I:
            paths=[len(adj[v]&adj[x]) for x in tiny if x!=v and adj[v]&adj[x]]
            if paths:
                assert len(adj[v])==D and len(paths)<=4 and sum(paths)<=5
                assert sum(m==2 for m in paths)<2 or len(paths)<=2
        assert 2*(D-1)*len(tiny)<=5*sum(len(adj[x])==D for x in I)+2*eW
    for d in (3,4,5):
        if D>=(d+1)*(d+3):
            small=sum(3<=len(adj[x])<=d for x in I)
            high=sum(len(adj[x])>=D-d+2 for x in I)
            assert (D-d+1)*small<=(2*d*d-d-2)*high+2*(d-1)*eW


def check_woodall_models():
    for D in range(3,26):
        E=set()
        for b in range(2):
            for i in range(D):
                w=b*D+i
                E.add((w,4*D-2+i))
                for j in range(D-1):
                    E.add((w,2*D+b*(D-1)+j))
        n=5*D-2
        A=neighbors(n,E)
        I=set(range(2*D,n))
        for x,N in enumerate(A):
            k=len(N)
            ordinary={}
            for y in N:
                assert sum(len(A[v])==D for v in A[y]-{x})>=D-k+1
                ordinary[y]=sum(len(A[v])>=2*D-k-len(A[y])+2 for v in A[y]-{x})
            for y in N:
                assert sum(ordinary[z]>=2*D-k-ordinary[y] for z in N-{y})>=D-ordinary[y]
        assert len(I)==3*D-2 and all(not(A[x]&I) for x in I)
        assert F(len(I),n)==F(3*D-2,5*D-2)


def check_short_paths(adj,deleted,colors):
    D=max(map(len,adj))
    missing=[set(range(D)) for _ in adj]
    for (v,w),c in colors.items():
        missing[v].remove(c)
        missing[w].remove(c)
    count=counter=0
    for a,b in (deleted,deleted[::-1]):
        for c in adj[b]-{a}:
            if colors[edge(b,c)] not in missing[a]:
                continue
            for d in adj[c]-{a,b}:
                if colors[edge(c,d)] not in missing[a]|missing[b]:
                    continue
                count+=1
                sets=[missing[x] for x in (a,b,c,d)]
                elementary=all(not s&t for s,t in combinations(sets,2))
                assert min(len(adj[b]),len(adj[c]))==D or elementary
                assert len(missing[d] & (missing[a]|missing[b]))<=1
                counter+=int(not elementary)
    return count,counter


def check_palette_cases():
    # Two terminal palettes contain at most four distinct colors. Relabel to 0..3.
    for first in combinations(range(4),2):
        for second in combinations(range(4),2):
            for bottom in second:
                equal_kite=bottom in first
                reciprocal_fork=bottom not in first and bool(set(first)-set(second))
                assert equal_kite or reciprocal_fork
    for terminals in range(1,5):
        for doubles in range(terminals+1):
            if terminals<=2 or doubles<=1:
                assert terminals+doubles<=5


def check_graphs(rules):
    stats=Counter()
    for name,n,E,critical,expected,explicit in suite():
        A=neighbors(n,E)
        seen={0}
        stack=[0]
        while stack:
            for w in A[stack.pop()]-seen:
                seen.add(w)
                stack.append(w)
        assert len(seen)==n
        D=max(map(len,A))
        independent=maximum_sets(A)
        alpha=len(independent[0])
        assert all(len(I)==alpha and all(not A[v]&I for v in I) for I in independent)
        assert expected is None or alpha==expected
        assert coloring(n,E,D) is None
        if not critical:
            assert any(coloring(n,E-{e},D) is None for e in sorted(E))
            stats['noncritical controls']+=1
            continue
        stats['critical graphs']+=1
        stats['critical maximum sets']+=len(independent)
        check_degree_inputs(A)
        if D>=3:
            assert F(alpha,n)<RATIO/(1+RATIO)
            assert F(alpha,n)<F(3*D-2,5*D-2)
        for I in independent:
            check_packing(A,I,D)
            if D in rules:
                T,R,caps,worst=rules[D]
                receipts=donor_payments(A,I,R,caps)
                for x,k in ((x,len(A[x])) for x in I):
                    loss=max(0,T-2-2*R) if k==2 else worst if k<=5 else 0
                    assert receipts[x]>=T-loss
        for e in sorted(E):
            if explicit=='clique':
                col=clique_split_coloring(D,e)
            elif isinstance(explicit,tuple):
                col=vertex_split_coloring(*explicit,e)
            elif explicit is not None:
                col=split_coloring(D,e)
            else:
                col=coloring(n,E-{e},D)
            check_deletion(A,E,e,col,independent,True)
            stats['critical deletions']+=1
            if D<=6:
                total,bad=check_short_paths(A,e,col)
                stats['short Kierstead paths']+=total
                stats['nonelementary short paths']+=bad
    assert stats['nonelementary short paths']>0
    return stats


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run Python with assertions enabled.')
    wood_count=23
    check_palette_cases()
    check_woodall_models()
    print('VAL and ordinary Woodall equality models:',wood_count,flush=True)
    print('Infinite tail from D =',TAIL,'has I/W strictly below',check_tail(),flush=True)
    counts,rules=finite_proof()
    print('Finite degrees 3 through',TAIL-1,dict(counts),flush=True)
    print('Graph verification:',dict(check_graphs(rules)),flush=True)
    print('Certified independence ratio is strictly below',RATIO/(1+RATIO))
