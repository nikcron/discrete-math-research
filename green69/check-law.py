"""Two exact ways to count the effect of the line cap in Green 69.

Run python3 -I check-law.py. The quantity tail(j) is the proportion
of residue pairs for which the first j choices all fail the criterion.
"""
from fractions import Fraction as Q
from math import gcd


def require(ok,message):
    if not ok:
        raise ArithmeticError(message)


def first(m,l):
    return m%9==0 and l%3==0


def rest(m,l):
    return m%10==0 and (l%10==0 or l%11==0 or (m%20==10 and l%13==0))


def suitable(m,l):
    return first(m,l) or first(l,m) or rest(m,l) or rest(l,m)


def nine(j):
    return Q(2,3) + Q(max(0,9-j)+2*(max(0,3-j)+max(0,6-j)),81)


def weight(k):
    return Q(max(0,11-k),11)*Q(max(0,26-k),26)


def larger(j):
    counts = [max(0,(j+9-u)//10) for u in range(10)]
    W = list(map(weight,counts))
    return (sum(W)**2-sum(t*t for t in W)+max(0,10-j))/100


def tail(j):
    return nine(j)*larger(j)


def moments():
    P = [tail(j) for j in range(110)]
    require(P[0]==1 and P[-1]==0 and all(p>q for p,q in zip(P,P[1:])),
            'Incorrect support')
    mean = sum(P[1:])
    second = sum((2*j-1)*p for j,p in enumerate(P) if j>=1)
    print('Shift, tail probability, mass at shift, decimal tail')
    for j in range(109):
        print(j,P[j],P[j]-P[j+1],format(float(P[j]),'.9f'))
    print('Mean',mean,float(mean))
    print('Second moment',second,float(second))
    print('Variance',second-mean*mean,float(second-mean*mean))
    print('Median',max(j for j,p in enumerate(P) if 2*p>=1))
    require((P[1],P[108],mean)==(Q(29203,32175),Q(64,1533675),Q(85457278,4601025)),
            'Unexpected distribution')


def cyclic(period,one_orientation):
    # For each possible total, the next favorable shift is deterministic.
    # Record the full histogram of distances, counting an absent success
    # or a distance greater than 109 as a distance of 110.
    hist = [0]*111
    for total in range(period):
        hits = [m for m in range(period) if
                one_orientation(m,total-m) or one_orientation(total-m,m)]
        if not hits:
            hist[-1] += period
            continue
        hits.append(hits[0]+period)
        for start,end in zip(hits,hits[1:]):
            delta = end-start
            for i in range(min(delta,110)):
                hist[i] += 1
            hist[-1] += max(0,delta-110)
    require(sum(hist)==period**2, 'Incorrect number of residue pairs')
    return [Q(sum(hist[j:]),period**2) for j in range(110)]


def rational_law(p,t):
    """Period histogram for reduced rational x=p/t in the range of the result.

    Validity as an extremal formula requires a sufficiently large denominator.
    The finite computation itself is valid for any such p,t.
    """
    require(t<2*p<2*t and gcd(p,t)==1, 'Expected a reduced fraction')
    D = Q(18*p-15*t,4*p-2*t)
    modulus = 25740
    hist = [0]*109
    for n in range(t*modulus):
        M = -((-p*n*D.denominator-t*D.numerator)//(t*D.denominator))
        L = n+9-M
        h = next(i for i in range(109) if suitable(M+i,L-i))
        hist[h] += 1
    return [Q(k,t*modulus) for k in hist]


def main():
    require(gcd(9,2860)==1 and 9*2860==25740,'Incorrect moduli')
    require(cyclic(9,first)==[nine(j) for j in range(110)], 'First factor check failed')
    require(cyclic(2860,rest)==[larger(j) for j in range(110)], 'Second factor check failed')
    print('Closed formula agrees with both exact cyclic counts.')
    moments()


if __name__ == '__main__':
    main()
