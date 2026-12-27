"""Check a reproducible sample of accepted and rejected kernel inputs.
All fully formed components in run/*.dat are also checked for their colour masks.
Usage after runall.py: python -B crosscheck.py
"""
import random
from pathlib import Path
from generate import bad
from glue import patterns,cover
import networkx as nx

def decode(word,mask):
    g=nx.Graph()
    g.add_nodes_from(range(3))
    edges=[(0,1),(1,2),(2,0)]
    for i,p in enumerate(edges):
        if mask&(1<<i):g.add_edge(*p)
    def line(i,j,length):
        mid=list(range(len(g),len(g)+length-1))
        nx.add_path(g,[i]+mid+[j])
        return mid
    if mask&8:line(0,1,2)
    if mask&32:
        x,_,z=line(0,1,4)
        g.add_edge(x,z)
    if mask&64:line(0,2,2)
    if mask&512:line(1,2,3)
    it=iter(word.decode())
    def read(ch):
        if ch in "abc":return "abc".index(ch)
        if ch=="*":
            a=read(next(it))
            b=read(next(it))
            r=len(g)
            g.add_edges_from([(r,a),(r,b)])
            return r
        assert ch in "[("
        end="]" if ch=="[" else ")"
        sons=[]
        for i in it:
            if i==end:break
            sons.append(read(i))
        r=len(g)
        nx.add_cycle(g,list(range(r,r+len(sons)+(1 if ch=="[" else 2))))
        for i,s in enumerate(sons):g.add_edge(r+1+i,s)
        return r
    for ch in it:
        root=read(ch)
        assert next(it)=='-'
        g.add_edge(root,read(next(it)))
    return g

def allowed(g,sig):
    fixed=dict(enumerate(map(int,sig)))
    def go():
        if len(fixed)==len(g):return True
        best={0,1,2,3}
        for x in g:
            if x not in fixed:
                left={0,1,2}-{fixed[u] for u in g[x] if u in fixed}
                if not left:return False
                if len(left)<len(best):
                    best=left;v=x
        for col in best:
            fixed[v]=col
            if go():return True
            del fixed[v]
        return False
    return go()

def review(expr,mask,tally):
    g=decode(expr,mask)
    hit=any(g.subgraph(c).number_of_edges()>=len(c)+4
            for c in nx.simple_cycles(g) if len(c)%2)
    assert bad(expr,mask)==int(hit),(expr,mask)
    tally[hit]+=1

if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    rng=random.Random(1091)
    seen=set()
    tally=[0,0]
    for f in sorted(Path('run').glob('*.dat')):
        mask=int(f.stem[1:-3])
        rows=f.read_bytes().splitlines()
        for w in rows:
            assert bad(w,mask)==0
            if w not in seen:
                g=decode(w,0)
                code=sum(1<<i for i,sig in enumerate(patterns) if not allowed(g,sig))
                assert code==cover(w)
                seen.add(w)
        for i in range(32):
            v=rng.choice(rows)
            review(v,mask,tally)
            review(v+rng.choice(rows),mask,tally)
    print("Distinct component words, all five colouring modes checked:",len(seen))
    print("NetworkX cycle-count samples agreeing with C (pass, reject):",tally)
