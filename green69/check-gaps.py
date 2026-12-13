"""Count runs of excluded order pairs for Green 69 by the Chinese remainder theorem."""
from fractions import Fraction


def run_counts(period, allowed):
    # For each t=m+l, vary m in cyclic order modulo period. Between two
    # consecutive allowed positions at distance d there are d-j starting
    # positions with a run of j forbidden choices if 1 <= j < d.
    result = [0]*(period+1)
    result[0] = period**2
    for t in range(period):
        yes = [m for m in range(period) if allowed(m,(t-m)%period)]
        if not yes:
            for j in range(1,period+1):
                result[j] += period
            continue
        yes.append(yes[0]+period)
        for a,b in zip(yes,yes[1:]):
            for j in range(1,b-a):
                result[j] += b-a-j
    return [Fraction(c,period**2) for c in result]


def first(m,l):
    return (m%9==0 and l%3==0) or (m%3==0 and l%9==0)


def second(m,l):
    def ok(x):
        return x%10==0 or x%11==0 or x%13==0
    return (m%10==0 and ok(l)) or (l%10==0 and ok(m))


def main():
    a = run_counts(9,first)
    b = run_counts(10*11*13,second)
    combined = [p*a[min(j,9)] for j,p in enumerate(b)]
    if combined[1] != Fraction(9671,10725):
        raise ArithmeticError("Unexpected density")
    last = max(j for j,p in enumerate(combined) if p)
    print("Maximum number of consecutive forbidden integer choices",last)
    print("Run length, exact residue fraction, decimal approximation")
    for j in range(1,last+2):
        print(j,combined[j],format(float(combined[j]),'.8f'))
    print("Sum",sum(combined[1:]),float(sum(combined[1:])))


if __name__ == '__main__':
    main()
