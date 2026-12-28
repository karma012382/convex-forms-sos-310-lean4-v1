"""Exact check independent of the Lean generators. No fitted coefficients or external libraries."""
from pathlib import Path
import sys,json
from fractions import Fraction as Q
from math import comb,factorial,prod
from collections import Counter
from itertools import product
from functools import cache
from math import comb as C, factorial as F
if not __debug__:
    sys.exit("Checks require assertions. Run without optimization.")
D=Path(__file__).resolve().parent
def detcheck(A):
    n=len(A);assert list(zip(*A))==list(map(tuple,A))
    B=[a[:] for a in A]
    # positive leading minors, reversed ordering
    prev=1
    for i in reversed(range(n)):
        p=B[i][i];assert p>0
        for j,k in product(range(i),repeat=2):
            B[j][k],rem=divmod(B[j][k]*p-B[j][i]*B[i][k],prev)
            assert not rem
        prev=p
    return prev
def row(l):
    R=[]
    for a in range(5):
        for i,w in enumerate((1,-1,0)):
            for b in range(6):
                e=l+2*a+w+1-2*b
                if 0<=e<=5-b and not(l==1 and e==5):R.append((a,i,b,5-b-e,e))
    return R
def rev(t):
    a,i,b,c,e=t
    return (4-a,(1,0,2)[i],c,b,e)
def key(t,s):return (t[0],s[0],t[1],s[1],t[-1]+s[-1])
def chk(H):
    return all(v==H[a+u,h+u,i,j,e]for (a,h,i,j,e),v in H.items()for u in range(-min(a,h),5-max(a,h)))
def fold(M,R,eps):
    E=[]
    for i,t in enumerate(R):
        j=R.index(rev(t))
        if i==j and eps==1:E.append([(i,1)])
        if i<j:E.append([(i,1),(j,eps)])
    A=[[sum(M[i][j]*x*y for i,x in e for j,y in f) for e in E]for f in E]
    detcheck(A);return len(A)
def decic(fail):
    obj=json.loads((D/'sos1.json').read_bytes());P=obj['P']
    assert obj['spin']==[0,1,2,4,6,8,10] and list(map(len,P))==[31,26,28,21,12,5,1]
    if fail:P[0][0][0]+=1
    H=Counter();cuts=[]
    K=Counter()
    # Restrict the output to (z,0,y). Input is (s,t,d).
    for l,M in zip(obj['spin'],P):
        R=row(l);assert len(M)==len(R)
        detcheck(M)
        if not l:assert (fold(M,R,1),fold(M,R,-1))==(17,14)
        for i,t in enumerate(R):
            S=Counter()
            for j,u in enumerate(R):
                v=M[i][j]
                for a,b in [(t,u),(rev(t),rev(u))]:
                    H[key(a,b)]+=v
                    S[key(a,b)]+=v
                    if i!=j:S[key(b,a)]+=v
                # At (z,0,y), the phase is carried entirely by the input.
                a,h,r,q,m=key(t,u);w=(1,-1,0)
                power=2*(a-h)+w[r]-w[q]
                d=(r==2)+(q==2)
                c=v*comb(4,a)*comb(4,h)*2**d
                # Re[(s+it)^k] * (s²+t²)^p
                p=(10-d-abs(power))//2
                for k in range(abs(power)//2+1):
                    for j0 in range(k+1):
                        e=abs(power)-2*k+2*j0
                        K[p+k-j0,10-m-e,e,m,d]+=c*comb(abs(power),2*k)*comb(k,j0)*(-1)**(k+j0)
            cuts.append(chk(S))
    assert chk(H)
    assert not any(cuts)
    B=Counter()
    for (i,r,k,m,d),v in K.items():
        if not v:continue
        assert r>=0 and r%2==0
        j=r//2
        # Average (U-a²)^i (X-b²)^j (D-ab)^k b^m a^d by pair counting.
        for x,y,z in product(range(i+1),range(j+1),range(k+1)):
            a,b=d+2*x+z,m+2*y+z
            assert (a+b)%2==0
            h=v*comb(i,x)*comb(j,y)*comb(k,z)*(-1)**(x+y+z)
            for t in range(a%2,min(a,b)+1,2):
                s,o=(a-t)//2,(b-t)//2
                num=comb(a,t)*comb(b,t)*factorial(t)*prod(range(1,2*s,2))*prod(range(1,2*o,2))
                B[i-x+s,j-y+o,k-z+t]+=Q(h*num,prod(range(3,a+b+2,2)))
    C={k:c*1287 for k,c in B.items() if c}
    assert C=={(0,0,10):68306380520148647905280,(4,4,2):-3206339327306334912000,(5,5,0):1061631579167622131200},C
    b=C[0,0,10]/1024
    gap=-(C[5,5,0]+C[4,4,2]/3)*11/1024
    assert gap==76787268176482325 and 100000*gap>115*b>0
    print('Pivots=124 LowerEntries=1578 Fold=17+14 SingleRowDeletionsPreservingShift=0/124')
    print('ScaledAverage',C,'Margin',gap/b)

# Exact spherical moments and zonal projections on powers.
@cache
def moment(n,a,b,single=False):
 return Q(2**a*F(a)*prod((1 if single else n-2)+2*i for i in range(b)),prod(n+2*i for i in range(a+b)))
@cache
def Z(n,l):
 # monic in h=2 cos(theta)
 c=[Q(0)]*(l+1); c[l]=Q(1)
 for j in reversed(range(l)):c[j]=c[j+1]*Q(-(2*j+2)*(2*j+1),(l-j)*(n+2*l+2*j-2))*2
 return c
@cache
def lam(n,d,k):
 a,h,i,j,m=k
 ny=(i==2)+(j==2)
 A=d-1+a-h+(i==0)+(j==1)
 B=d-1-a+h+(i==1)+(j==0)
 raw=[]
 for l in range(d+1):
  w=0
  for r in range(2*l+1):
   s=r+A-B; v=2*l-r-s
   if min(s,v)<0 or (v+ny)%2: continue
   w+=C(2*l,r)*C(2*l-r,s)*2**(v+ny)*moment(n,A+r,(v+ny)//2,True)*moment(n,d-(m-r-s)//2,(m+v)//2)
  raw.append(w*C(d-1,a)*C(d-1,h))
 return tuple(sum(x*y for x,y in zip(raw,Z(n,l)))/sum(z*4**(d+j)*moment(n,0,d+j,True) for j,z in enumerate(Z(n,l))) for l in range(d+1))

def dual(filename,fail):
    obj=json.loads((D/filename).read_bytes())
    assert (obj['n'],obj['d'])==(3,6)
    h=obj['h']
    if filename=='dual12.json':
        s=obj['S']
        t,*v=obj['z']
        assert Q(s,t)==Q(2500000000000000000000000000000,2501624464991612021326021725227)
    else:
        s=Q(obj['mu_num'],obj['mu_den'])
        t=1
        v=[Q(z,obj['S_Z']) for z in obj['z']]
        assert s==Q(49,50) and sum(map(abs,v))==Q(5308801563,10**10)
        # Even allowing 1/27 dispersion above or below the fourth multiplier.
        assert s+sum(map(abs,v))/27<1
    assert h>0 and 0<s<t and len(v)==4 and len(obj['W'])==435
    if fail:obj['W'][0][-1]+=1
    W={}
    for a,b,i,j,m,c in obj['W']:
        for x,y,u,w in [(a,b,i,j),(b,a,j,i)]:
            for k in [(x,y,u,w,m),(5-x,5-y,(1,0,2)[u],(1,0,2)[w],m)]:
                assert W.setdefault(k,c)==c
    assert len(W)==1542
    keys=set()
    sizes=[]
    for spin in range(-12,13):
        rows=[(a,i,e) for a in range(6) for i,w in enumerate((1,-1,0))
              for b in range(7) for e in [spin-2*b+2*a+1+w] if 0<=e<=6-b]
        def entry(x,y):
            a,i,e=x
            b,j,f=y
            k=(a,b,i,j,e+f)
            keys.add(k)
            return W[k]
        detcheck([[entry(x,y) for y in rows] for x in rows])
        if spin>=0:sizes.append(len(rows))
    assert sizes==[42,38,39,33,32,25,22,15,12,7,5,2,1] and keys==set(W)
    columns={(b-a,i,j,m) for a,b,i,j,m in keys}
    assert len(columns)==397
    for delta,i,j,m in sorted(columns):
        group=[(a,a+delta,i,j,m) for a in range(6) if 0<=a+delta<6]
        L=[sum(col) for col in zip(*(lam(3,6,k) for k in group))]
        rhs=h*(s*L[0]-t*L[2]+sum(w*(y-L[2]) for y,w in zip(L[3:],v)))
        assert sum(W[k] for k in group)==rhs,(delta,i,j,m)
    print(filename,'keys',len(W),'columns',len(columns),'rows',sum(sizes),'plus reflected blocks, bound',Q(s,t))

if __name__=='__main__':
    if sys.argv[1:] not in ([],['--force-fail']):
        sys.exit('usage: verify.py [--force-fail]')
    bad=0
    for name in ['decic','dual12.json','dual12b.json']:
        try:
            if name=='decic':decic(bool(sys.argv[1:]))
            else:dual(name,bool(sys.argv[1:]))
        except (AssertionError,KeyError,IndexError,ValueError,ZeroDivisionError) as e:
            bad+=1
            print('Rejected',name,str(e)[:160])
    print(f'FloatOps=0 BAD={bad} EXIT={int(bool(bad))}')
    sys.exit(int(bool(bad)))
