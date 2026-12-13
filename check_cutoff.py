"""Independent audit from the LaTeX via the transform of exponential order statistics."""
from pathlib import Path
import re
import ast
from math import prod
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

base=Path(__file__).resolve().parent
text=(base/'primitive-sets.tex').read_text().split(r'\label{cutoff}')[1].split(r'\bottomrule')[0]
rows=[{}]
for line in text.splitlines():
    if re.match(r'^\d+ & ',line):
        assert int(line.split(' & ')[0])==len(rows)
        entries=re.findall(r'(\d+)\{:\}(\d+)',line)
        row={int(k):int(v) for k,v in entries}
        assert sum(row.values())==50000 and len(entries)==len(row)
        assert all(1<=k<=35 and v>0 for k,v in row.items())
        rows.append(row)
assert len(rows)==11
code=(base/'verify.py').read_text()
assert ast.literal_eval(code.split('def verify_cutoff():')[1].split('rows=')[1].split('W=')[0].strip())==rows[1:]
rows.append(rows[-1])
for left,right in zip(rows[1:],rows[2:]):
    for j in range(35):
        tail=lambda row:sum(v for i,v in row.items() if i>j)
        assert tail(right)<=2*tail(left)
        if j==0: assert tail(right)<2*tail(left)
print('All table entries reproduced and monotone tails verified')
# Compute exact coefficient lists using weighted products of exponential transforms.
def mul(A,B):
    out=[0]*(len(A)+len(B)-1)
    for j,a in enumerate(A):
        for k,b in enumerate(B):
            out[j+k]+=a*b
    return out
def add(A,B,c=1):
    out=[0]*max(len(A),len(B))
    for j,a in enumerate(A):out[j]+=a
    for j,b in enumerate(B):out[j]+=b*c
    return out
def quotient(A,h):
    # divide by y+h
    B=[0]*(len(A)-1)
    for i in reversed(range(len(B))):
        B[i]=A[i+1]-(h*B[i+1] if i+1<len(B) else 0)
    assert A[0]==h*B[0]
    return B
D=50000
for e in range(11):
    m=max(6900-694*e,0)
    num=[0]
    den=[1]
    for i,v in enumerate([10,-3,-7,3,-3]):
        h=m+i*1000
        partial=[[1]]
        for k in range(1,36):
            partial.append(mul(partial[-1],[h+6000*k,1]))
        Q=partial[-1]
        def transform(r):
            P=[0]
            for a,w in rows[r].items():
                P=add(P,partial[35-a],w*prod(6000*k for k in range(36-a,36)))
            return P
        P=transform(e)
        P1=transform(e+1)
        # (20 D / v_i) I_{e,i} = 2 A_e + y (D - 2 A_e + A_{e+1})/(y+1000i)
        W=add(add(P1,Q,D),P,-2)
        if e==0:
            N=mul([m,1],W)
            if i==0:
                N=quotient(N,h)
            else:
                Q=mul([h,1],Q)
        else:
            N=add(mul([m,1],quotient(W,h)),P,2)
            if i:
                Q=mul([h,1],Q)
                N=mul([h,1],N)
        num=add(mul(num,Q),mul(N,den),v)
        den=mul(den,Q)
    while num[-1]==0:num.pop()
    normalized=add(mul(num,[m+693*e-10,1]),den,-20000*D)
    assert len(normalized)==180 and normalized[-1]==0 and min(normalized[:-1])>0
    # if t below min normalised[t] / numerator[t], we can increase 0.01 by t/1000.
    assert min(num)>0
    ratios=[Fraction(x,y) for x,y in zip(normalized,num)]
    print('e',e,'all 179 coeffs positive, maximal denominator shift under this check',float(10+min(ratios))/1000,'bottleneck power',ratios.index(min(ratios)))
