"""Finite checks accompanying version 2. Run with Python 3.10 or later.

All tests use exact arithmetic. The small digit bases are test cases for
the finite permutation, not the digit sizes used for the limiting action.
"""
from fractions import Fraction as Q
from itertools import permutations, product
from math import lcm
from collections import Counter


def box(p, n, plus, cost, swap):
    out = []
    for a, j in product(range(len(p)), range(n)):
        r = n - 1 - j if plus else j
        t = r + cost[a]
        turn = not (0 <= t < n)
        y, k = (p[swap[a]], r) if turn else (p[a], t)
        error2 = (2*k-n+1) + (1 if plus else -1)*(2*j-n+1) - 2*cost[a]
        assert abs(error2) == (2 if turn else 0)
        if turn:
            assert j in (0, n-1) and abs(cost[a]) == 1
        out.append(n*y+k)
    assert sorted(out) == list(range(len(out)))
    return tuple(out)


def digit_checks():
    count = 0
    for k in (2,3,4):
        for p in permutations(range(k)):
            for a, b in product(range(k), repeat=2):
                beta = [(i == a) - (i == b) for i in range(k)]
                swap = [b if i == a else a if i == b else i for i in range(k)]
                for plus, n in product((False, True), range(2,9)):
                    box(p,n,plus,beta,swap)
                    count += 1
    # A further turn may alter old digits. Test the common majorant.
    for plus, second in product((False,True), repeat=2):
        n, m = 4, 64
        p = box([1,0],n,plus,[1,-1],[1,0])
        for a,b in permutations(range(2*n),2):
            beta = [(i==a)-(i==b) for i in range(2*n)]
            swap = [b if i==a else a if i==b else i for i in range(2*n)]
            q = box(p,m,second,beta,swap)
            for x,y in enumerate(q):
                old, digit = divmod(x,m)
                block, j = divmod(old,n)
                k = y//m % n
                err = (2*k-n+1)+(1 if plus else -1)*(2*j-n+1)-2*(1-2*block)
                assert abs(err) <= 2*(j in (0,n-1)) + 6*n*(digit in (0,m-1))
            count += 1
    print("Reflected bijections and old-digit error checks:",count)


def cycle_checks():
    # For a chosen external subset and the last internal edge,
    # every subsequent cycle edge is forced at the next vertex.
    count = good = 0
    for k in (*range(1,9),18):
        for external in range(1 << k):
            total = 0
            for start in (0,1):
                last = start
                for j in range(2*k+1):
                    port = ((external >> (j//2)) & 1) if j%2 == 0 else 0
                    last = 1-last-port
                    if last < 0:
                        break
                else:
                    total += last == start
            assert total == int(external.bit_count() == 1)
            count += 1
            good += total
    print("Port subsets:",count,"with a unique completion:",good)


def guard_checks():
    valid = []
    for x,y,a,b,c,d in product((0,1),repeat=6):
        if x+y+a == a+b+c == b+d == c+d == 1:
            valid.append((x,y,a,b,c,d))
    assert valid == [(0,0,1,0,0,1)]
    # Two copies, active ports connected across the copies. Each w and q
    # has its own private set. For k = 18 the cluster size is 113.
    k = 18
    h = 2*k+1
    size = h+4*(k+1)
    assert size == 113
    for active in (set(),set(range(k)),{0,1,2,3,4},{5},set(range(5,17)),set(range(0,k,2))):
        s,r = {},{}
        def add(t,*z):
            for a,b in zip(z,z[1:]+z[:1]):
                assert a not in t
                t[a] = b
        for offset in (0,size):
            add(s,*range(offset,offset+h))
            for i in range(k+1):
                v = offset+2*i
                w = v+1 if i<k else v
                g = offset+h+4*i
                add(s,g,g+1)
                add(s,g+2,g+3)
                add(r,g+1,g+2,g+3)
                if i in active or i == k:
                    add(r,w,g)
                else:
                    add(r,v,w,g)
        for i in active:
            add(r,2*i,size+2*i)
        neighbors = [set() for _ in range(2*size)]
        for t,period in ((s,lcm(h,2)),(r,6)):
            assert sorted(t.values()) == sorted(t.keys()) == list(range(2*size))
            for a,b in t.items():
                assert a!=b
                neighbors[a].add(b)
                neighbors[b].add(a)
                y = a
                for _ in range(period):
                    y = t[y]
                assert y == a
        assert set(map(len,neighbors)) == {2,3}
    print("Guard and permutation checks: 6 activation patterns, 226 vertices each")


def test_rules():
    labels = ("off","end",0,1)
    flag = lambda a: int(a == 1)
    cases=0
    for a,b,x in product(labels,labels,(0,1)):
        for u,v in ((a in (0,1),b!="off"), (a=="end",b!="off"),
                    (x^a if a in (0,1) else 0,flag(b))):
            assert (Counter([int(u),int(not v)]) == Counter([0,1])) == (u==v)
            cases += 1
    for n in range(10):
        for x in product((0,1),repeat=n):
            f = 0
            for b in reversed(x):
                f ^= b
            assert f == sum(x)%2
    # The mass of an outgoing shared slot at depth r is w_r/64.
    # An incoming slot costs w_r/16. There are two incoming tests
    # for a zero child and one for a one child.
    for r in range(12):
        w = Q(1,2*4**r)
        for incoming in ((1,2) if r else (0,)):
            cost = 3*w/64 + incoming*w/16
            assert w-cost > 0
        assert sum((2**i)*Q(1,2*4**i) for i in range(r+1)) == 1-Q(1,2**(r+1))
    print("Slot cases:",cases,"parity lengths: 0-9, row depths: 0-11")


def marker_checks():
    # Check the exact change-of-minimum formula on integer intervals.
    cases = 0
    for n in range(1,6):
        for g in range(-2,3):
            e = set(range(n))
            f = {j-g for j in e}
            union = sorted(e|f)
            changes = total = 0
            for order in permutations(union):
                first = lambda s: next(a for a in order if a in s)
                changes += first(e) != first(f)
                total += 1
            assert Q(changes,total) == Q(len(e^f),len(e|f))
            cases += 1
    print("Priority-marker probabilities:",cases)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O. These tests use assertions.")
    digit_checks()
    cycle_checks()
    guard_checks()
    test_rules()
    marker_checks()
    print("All finite checks passed.")
