"""Independent check for PC-90318 at order 67. Python 3.10+, no packages."""
from functools import reduce
from operator import xor
from collections import Counter

weight = int.bit_count
bits = [1 << j for j in range(6)]
odd = [z for z in range(1,64) if weight(z)%2]
even = [z for z in range(1,64) if not weight(z)%2]

def compatible(x):
    return not x or weight(x)%2

def fits(g,h):
    return all(compatible(a&b) for a in g for b in h)

def subsets(pool, n, test):
    if n == 0:
        yield ()
        return
    for i,a in enumerate(pool):
        for tail in subsets([b for b in pool[i+1:] if test(a&b)], n-1, test):
            yield (a,) + tail

def choices(pool,n,test):
    return [g for g in subsets(pool,n,test) if reduce(xor,g)==63]

def gram(g):
    return all(reduce(xor,(v for v in g if v&i),0) == 63^i for i in bits)

pure = [g for n in range(1,6) for g in choices(even,n,compatible)]
side = [g for n in (2,4,6) for g in choices(odd,n,lambda x:weight(x)%2==0)]

def configurations():
    for a in side:
        if len(a)!=2:
            continue
        partners = [b for b in side if fits(a,b)]
        for b in partners:
            for c in partners:
                if len(b)+len(c)>8 or not fits(b,c):
                    continue
                for q in pure:
                    if len(a+b+c+q) in (10,11) and fits(a+b+c,q) and gram(a+b+c+q):
                        yield a,b,c,q

def allowed(a,b,c,q):
    # u marks groups with odd intersection on B. Nonempty even hits require odd overlap on P.
    for z in range(1,64):
        if not fits((z,),q):
            continue
        for u in range(8):
            if (weight(z) + bool(u))%2 != 1:
                continue
            if all(all(weight(z&v)%2==0 for v in g) if u>>i&1
                   else fits((z,),g) for i,g in enumerate((a,b,c))):
                yield z,u

def test(a,b,c,q):
    m = a+b+c+q
    choices = list(allowed(a,b,c,q))
    single = [z for z,u in choices if not u]
    joint = [z for z,u in choices if u]
    def clique(i):
        return all(weight(z&w)%2 for z in single for w in single if z&w&i)
    def count(s,i):
        return sum(bool(v&i) for v in s)
    if any(count(m,i)<=8 and not any(i&z for z in joint) and clique(i) for i in bits):
        return 'one label'
    low = sum(i for i in bits if count(q,i)==1)
    assert weight(low)==2
    for i in bits:
        if low&i:
            assert count(m,i)==4
        else:
            assert count(m,i)==6 and count(q,i)==3 and clique(i)
    assert all(weight(z)<=2*weight(z&low) for z in joint)
    return 'two classes'

if __name__ == '__main__':
    counts = Counter((len(a+b+c+q),test(a,b,c,q)) for a,b,c,q in configurations())
    print(counts)
    assert counts and all(m==11 for m,_ in counts)


