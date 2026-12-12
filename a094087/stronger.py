"""Verify the cyclic inequality combining isolated pairs and five-unit bands."""
from collections import deque
from itertools import product


def base(a,b,c,lo,hi,limit):
    """Lower bound for the recentered base and all possible capped excesses."""
    p=max(0,a)+max(0,c)
    if b==lo:
        if p<1-3*b and hi not in (a,c):
            return 0, ()
        return max(-7*b-15,(7*p-52)//3), range(limit+1)
    cost=(7*b if b>=0 else 35*b)-29+14*p
    if b<0:
        cost=max(cost,-7*b-15)
    x=a+3*b+c-1
    lower=0 if lo in (a,c) else min(limit,x)
    upper=limit if hi in (a,b,c) else min(limit,x)
    return cost,range(max(0,lower),upper+1)


def credit(a,b,x,d,e):
    """Thirteen times the excess less the allowed incoming charge."""
    if x < 2:
        return 13*x
    if b<2 and d<2:
        return 13*x-(10*(x//3) if b and d else 0)
    if not b or not d:
        return 8*x
    def permit(s,t):
        if not s or t<2:
            return 0
        return 1 if t==2 else (2*x)//3
    return 8*max(0,x-permit(a,b)-permit(e,d))


def update(hist,e):
    a,b,x,d,suffix = hist
    word = suffix+str(min(3,e))
    cost=credit(a,b,x,d,e)+(26 if word.endswith('00200') else 0)+(10 if word.endswith('0021200') else 0)
    suffix=max((p for p in ('','0','00','002','0020','0021','00212','002120') if word.endswith(p)),key=len)
    return (min(1,b),min(3,x),d,e,suffix),cost


def verify(lo=-6,hi=13,limit=7):
    alpha=range(lo,hi+1)
    costs={(a,b):[(c,)+base(a,b,c,lo,hi,limit) for c in alpha] for a,b in product(alpha,repeat=2)}
    init=(0,0,0,0,'00')
    todo=[init]
    index={init: 0}
    steps=[]
    for h in todo:
        line=[]
        for e in range(limit+1):
            t,price=update(h,e)
            if t not in index:
                index[t]=len(todo)
                todo.append(t)
            line.append((index[t],price))
        steps.append(line)
    dist={(a,b,h):0 for a,b,h in product(alpha,alpha,range(len(todo)))}
    q=deque(dist)
    in_q=set(dist)
    while q:
        u=q.popleft()
        in_q.remove(u)
        a,b,h=u
        du=dist[u]
        for c,basic,possible in costs[a,b]:
            if du+basic>=0:
                continue
            for e in possible:
                h2,price=steps[h][e]
                v=(b,c,h2)
                dv=du+basic+price
                if dv<dist[v]:
                    dist[v]=dv
                    if dv < -92:
                        raise ValueError('unexpected potential below -92')
                    if v not in in_q:
                        in_q.add(v)
                        q.append(v)
    total=0
    for (a,b,h),score in dist.items():
        for c,basic,possible in costs[a,b]:
            for e in possible:
                h2,price=steps[h][e]
                if dist[b,c,h2]>score+basic+price:
                    raise ValueError('potential fails')
                total+=1
    return len(todo),len(dist),total,min(dist.values())


if __name__ == '__main__':
    print(verify())
