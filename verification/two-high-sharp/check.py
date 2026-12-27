"""Rebuild the low-vertex components without using the proposed leaf bounds.
Python 3.12 + NetworkX 3.7. Usage: python check.py 12
"""
from itertools import product, permutations
from collections import Counter
import sys
import networkx as nx


def sizes(t, n, i=0):
    if i == len(t):
        if n == 0:
            yield ()
        return
    for k in range(1, n - (len(t) - i - 1) + 1, 2):
        if (k == 1 and 1 <= t.degree[i] <= 3) or (k >= 3 and k >= t.degree[i]):
            for rem in sizes(t, n - k, i+1):
                yield (k,) + rem


def ports(k,d):
    if k == 1:
        yield (0,)*d
    elif d == 0:
        yield ()
    else:
        for p in permutations(range(1,k), d-1):
            if p <= tuple(k-j for j in p):
                yield (0,) + p


def components(n):
    for b in range(1+(n%2==0), n+1, 2):
        for t in [nx.empty_graph(1)] if b == 1 else nx.nonisomorphic_trees(b):
            for sz in sizes(t,n):
                start = [sum(sz[:i]) for i in range(b)]
                rows = [sorted(t[i]) for i in range(b)]
                block_edges = [(start[i]+j, start[i]+(j+1)%k)
                               for i,k in enumerate(sz) if k>1 for j in range(k)]
                for pos in product(*(ports(k,len(rows[i])) for i,k in enumerate(sz))):
                    def port(i,j):
                        return start[i] + pos[i][rows[i].index(j)]
                    edges = block_edges + [(port(i,j),port(j,i)) for i,j in t.edges()]
                    adj = [set() for _ in range(n)]
                    for i,j in edges:
                        adj[i].add(j)
                        adj[j].add(i)
                    single = [i for i in range(n) if len(adj[i]) == 2]
                    both = [i for i in range(n) if len(adj[i]) == 1]
                    for bits in product(range(2),repeat=max(0,len(single)-1)):
                        left = both.copy()
                        right = both.copy()
                        for i,c in zip(single,(0,)+bits):
                            (left,right)[c].append(i)
                        if not left or not right:
                            continue
                        same = can_colour(adj,left,right,0)
                        different = can_colour(adj,left,right,1)
                        if not (same and different):
                            yield (n,edges,left,right,same,different)


def can_colour(adj,left,right,colour):
    # Fixed colours at the two hubs. Bitsets list remaining options.
    available = [7]*len(adj)
    for i in left:
        available[i] &= ~1
    for i in right:
        available[i] &= ~(1<<colour)
    def solve(av):
        u = min(range(len(av)),key=lambda i:av[i].bit_count())
        if av[u] == 15:
            return True
        bits = av[u]
        while bits:
            x = bits & -bits
            bits ^= x
            new = av.copy()
            new[u] = 15
            for j in adj[u]:
                if new[j]!=15:
                    new[j] &= ~x
            if solve(new):
                return True
        return False
    return solve(available)


def assemble(comps,edge):
    g=nx.Graph()
    if edge:
        g.add_edge(-1,-2)
    offset=0
    for n,edges,left,right,_,_ in comps:
        g.add_edges_from((i+offset,j+offset) for i,j in edges)
        for hub,neighbours in [(-1,left),(-2,right)]:
            g.add_edges_from((hub,i+offset) for i in neighbours)
        offset+=n
    return g


def short(g):
    for c in nx.simple_cycles(g):
        if len(c)%2:
            s=set(c)
            if sum(len(s.intersection(g[u])) for u in c)>=2*(len(c)+4):
                return False
    return True


def main(N):
    pool={n:list(components(n)) for n in range(2,N-1)}
    def candidates(n):
        for c in pool[n]:
            if not c[5]:
                yield assemble([c],c[4])
        for i in range(2,n-1):
            for a in pool[i]:
                if a[4] or not a[5]:
                    continue
                for b in pool[n-i]:
                    if b[5] or not b[4]:
                        continue
                    yield assemble([a,b],False)
                    yield assemble([a,(b[0],b[1],b[3],b[2],*b[4:])],False)
    for n in range(4,N+1):
        count=Counter()
        found=[]
        for g in candidates(n-2):
            if min(g.degree[-1],g.degree[-2])<4:
                continue
            assert len(g)==n and all(g.degree[i]==3 for i in range(n-2))
            count['layouts']+=1
            if not short(g):
                continue
            count['smallM']+=1
            if not any(nx.is_isomorphic(g,h) for h in found):
                found.append(g)
        print(n, count['layouts'],count['smallM'],len(found),flush=True)
        for g in found:
            print(' witness:',sorted(g.edges()),flush=True)


if __name__=='__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 12)
