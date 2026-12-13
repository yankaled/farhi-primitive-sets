"""Finite checks for 'Sharp Erdős sums on primitive sets'.
Use Python 3.10+ with assertions enabled. Only rational arithmetic is used.
"""
from fractions import Fraction as F
from math import factorial, prod, isqrt, comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

V = [F(i,10) for i in (10,-3,-7,3,-3)]
U = [F(i,10) for i in (10,0,-15,10,-5)]
a, b, c = F(78,100), F(9,10), F(31,100)

def zeta_test(P, lower):
    # List terms (r,A,B) for (A+Bt) exp((6-r)t) in the two tests.
    coeff = {}
    def add(r,A,B):
        u,v=coeff.get(r,(0,0))
        coeff[r]=u+A,v+B
    sign = 1 if lower else -1
    add(0,0,2*sign)
    for j,z in enumerate(P):
        v=-sign*z
        add(j,0,2*v)
        add(j+F(109 if lower else 110,100),0,2*v/3)
        add(j+F(138 if lower else 161,100),v,0 if lower else v/5)
    terms=sorted((6-r,A,B) for r,(A,B) in coeff.items() if A or B)
    K=16
    def C(m): return sum(A*u**m+B*m*u**(m-1) for u,A,B in terms)
    assert sum(A for u,A,B in terms)==C(1)==0
    assert all(C(m)>0 for m in range(2,K))
    cutoff = F(5 if lower else 2,1000)
    assert all(C(m)>cutoff*m*5**(m-1) for m in range(2,K))
    v,A,B=terms[-1]
    assert A==0 and B>0 and all(0<u<=v for u,_,_ in terms)
    tail=B*v**(K-1)+sum((min(F(0),a0)*u/K+min(F(0),b0))*u**(K-1)
                         for u,a0,b0 in terms[:-1])
    assert tail>v**(K-1)*F(3 if lower else 520,1000)
    print('Zeta', 'lower' if lower else 'upper', 'leading base',v,
          'normalized tail exceeds', (tail*10000//v**(K-1)), '/ 10000')

def W(s,upper=False):
    return sum(z/(s+j) for j,z in enumerate(U if upper else V))

def A(s): return s*(W(s)-W(s+1)/2)
def D(s,k=5): return prod(s+j for j in range(1,k+1))

def polynomial(label,start,degree,func,actual,minimum):
    # Interpolate at degree+1 consecutive integers, in powers of s-start.
    values=[func(F(start+i)) for i in range(degree+1)]
    co=[F(0)]*(degree+1)
    basis=[F(1)]
    for i in range(degree+1):
        for j,z in enumerate(basis):
            co[j]+=values[0]*z/factorial(i)
        values=[y-x for x,y in zip(values,values[1:])]
        basis=[x-i*y for x,y in zip([0]+basis,basis+[0])]
    assert all(x>=0 for x in co) and co[0]>0
    while not co[-1]: co.pop()
    assert len(co)==actual+1 and min(co)==minimum and minimum>0
    print(label,'degree',len(co)-1,'minimum coefficient',min(co))

def transform_tests():
    for var in ('1','s'):
        def even(s):
            r=F(1) if var=='1' else s
            return D(s)*((s-c*r+a)*(A(s)+r*W(s+1)/2)-1)
        polynomial('even '+var,2,6,even,4 if var=='1' else 5, F(87,100) if var=='1' else F(19,50))
    def possible(s):
        return D(s,6)*((s+a)*s*(W(s)-W(s+2)/4)-1)
    def forced(s):
        G=s*(W(s,True)-W(s+1,True)/2)+W(s+1,True)/20-11*W(s+2,True)/40
        return D(s,6)*(1-(s+b)*G)
    polynomial('possible',1,7,possible,6,F(1,2))
    polynomial('forced',1,7,forced,5,F(1,20))
    for start,d in [(2,8),(4,21),(6,55),(8,149)]:
        def odd(s):
            u=3*s/2
            return D(s)*D(u)*((s+a)*(A(s)+2*A(u)/(3*d))-1)
        polynomial('odd '+str(start),start,11,odd,10,F(27,8*d))
    polynomial('odd tail',10,6,lambda s:D(s)*((s+a)*A(s)-1),4,F(9,50))

def log_bounds(z):
    # 2 sum_{j>=0} u^(2j+1)/(2j+1), after range reduction.
    if z>=2:
        l,h=log_bounds(z/2)
        return l+log2[0],h+log2[1]
    assert z>=1
    return series(z)

def series(z):
    u=(z-1)/(z+1)
    v=sum(2*u**(2*j+1)/(2*j+1) for j in range(12))
    return v,v+2*u**25/(25*(1-u*u))

log2=series(F(2))

def constants():
    for n in range(1,7):
        s=F(n)
        assert D(s)*A(s)==s**4+F(72,5)*s**3+F(737,10)*s**2+F(1611,10)*s+120
    for k,u,v in [(2,69,70),(3,109,110),(4,138,139),(5,160,161),(300,570,571)]:
        lo,hi=log_bounds(F(k))
        assert u<100*lo<=100*hi<v
    for j,d in [(2,8),(3,21),(4,55),(5,149)]:
        assert log_bounds(F(d))[0]>j
    primes=[i for i in range(2,301) if all(i%j for j in range(2,isqrt(i)+1))]
    assert len(primes)==62
    for h,u,v,r in [(a,847,848,164),(b,799,800,162)]:
        lo,hi=[sum(1/(p*(h+log_bounds(F(p))[ix])) for p in primes) for ix in [1,0]]
        assert u<1000*lo<=1000*hi<v
        l,t=log_bounds(F(300))
        assert r<1000*log_bounds(1+h/t)[0]/h<=1000*log_bounds(1+h/l)[1]/h<r+1
        assert 2/(3*l**3)<F(4,1000)
    print('Logarithms and prime sums passed')

def verify_cutoff():
    N,rate,den=35,6,50000
    rows=[
        {1: 418, 3: 361, 4: 1096, 9: 2186, 13: 1338, 14: 1340, 22: 6101, 23: 3529, 33: 33631},
        {1: 752, 3: 906, 4: 1024, 7: 2822, 14: 4383, 15: 5087, 28: 19389, 29: 15637},
        {1: 1004, 3: 870, 4: 2119, 9: 190, 10: 8272, 24: 12112, 25: 25433},
        {1: 1172, 2: 777, 6: 5230, 7: 2259, 21: 11982, 22: 28580},
        {1: 1426, 4: 3045, 5: 2785, 19: 19113, 20: 23631},
        {1: 1428, 3: 3877, 4: 208, 17: 2741, 18: 41746},
        {1: 1347, 2: 3203, 16: 10552, 17: 34898},
        {1: 3949, 15: 6489, 16: 39562},
        {1: 4399, 15: 32179, 16: 13422},
        {1: 4068, 2: 926, 4: 278, 12: 2520, 15: 42208},
    ]
    W=[[row.get(i+1,0) for i in range(N)] for row in rows]
    assert len(W)==10
    assert 1000*log_bounds(F(1000))[0]>6900
    assert 693<1000*log2[0]<1000*log2[1]<694
    # X = exp(-rate*t), B_e = sum c_j X^j, stored times den
    C=[[den]+[0]*N]
    for e,row in enumerate(W,1):
        assert all(x>=0 for x in row) and sum(row)==den
        c=[0]*(N+1)
        for j in range(N):
            s=sum(row[j:])
            assert e==1 or s<=2*sum(W[e-2][j:])
            for k in range(j+1):
                c[N-j+k]+=s*comb(N,j)*comb(j,k)*(-1)**k
        C.append(c)
    C.append(C[-1])
    def times(h,d):return [d*x+y for x,y in zip(h+[0],[0]+h)]
    for e in range(len(C)-1):
        m=max(6900-694*e,0)
        # numerator f over denominator g
        f,g=[-20*den],[1]
        for j,(w,z) in enumerate(zip(C[e],C[e+1])):
            for i,v in enumerate((10,-3,-7,3,-3)):
                r=i+rate*j
                if not r:continue
                u=v*(r*z-2*i*w)
                f=[x+u*y for x,y in zip(times(f,m+1000*r),times(g,m+693*e-10))]
                g=times(g,m+1000*r)
        assert len(f)==180 and f[-1]==0 and min(f[:-1])>0
        print("Cutoff e =", e, "degree 178, all coefficients positive")

if __name__=='__main__':
    constants()
    zeta_test(V,True)
    zeta_test(U,False)
    transform_tests()
    verify_cutoff()
