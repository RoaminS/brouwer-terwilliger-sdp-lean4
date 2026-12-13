"""Run with python3 -B deliverable/verify_sdp_v1.py from the run directory."""
import json,copy,hashlib,csv
from math import comb as C, factorial
from pathlib import Path
from itertools import product,combinations_with_replacement
from collections import defaultdict
from functools import lru_cache
try:
    from gmpy2 import mpq as Q
except ImportError:
    from fractions import Fraction as Q
def require(b):
    if not b: raise ValueError('rejected')
def gram(F,n):
    require(all(len(r)==n and all(type(x)==int for x in r) for r in F))
    A=[[sum(r[i]*r[j] for r in F) for j in range(n)] for i in range(n)]
    # independent unit lower LDL, including exact null pivots
    L=[[Q(int(i==j)) for j in range(n)] for i in range(n)]
    D=[]
    for i in range(n):
        for j in range(i,n):
            v=Q(A[j][i])-sum(L[i][k]*L[j][k]*D[k] for k in range(i))
            if j==i:
                require(v>=0);D.append(v)
            elif D[i]:L[j][i]=v/D[i]
            else:require(v==0)
    require(all(sum(L[i][k]*L[j][k]*D[k] for k in range(n))==A[i][j]
                for i in range(n) for j in range(n)))
    return A
def strict(W):
    require(set(W)=={'L','v','scale'} and len(W['L'])==6 and len(W['v'])==8)
    require(all(type(x)==int for x in W['v']) and type(W['scale'])==int and W['scale']>0)
    G=[gram(F,8) for F in W['L']]
    # If 11 neighbours shared 3 positions with the centre, their total
    # pair intersection, including loops, would have incompatible bounds.
    require(5*33-6*12+15*99-56*14==794>11*12+110*6)
    def harm(n,i,j,t):
        u=(n-1)*(n-2)
        return n*t-i*j,u*(t*t-t)-2*(n-1)*t*(i*j-i-j+1)+(i*i-i)*(j*j-j)
    def f(i,j,h,g):
        a,b,c=[12 if k==7 else k for k in (i,j,h)]
        p,s=harm(12,a,b,g)
        q,t=harm(14,12-a,12-b,c-g)
        return (2*sum(B[i][j]*z for B,z in zip(G,[1,p,q,s,t,p*q]))
          + W['v'][i]*(82 if j==7 else -1)+W['v'][j]*(82 if i==7 else -1)
          + W['scale']**2*(10*((i==3)+(j==3))-166*(i==j==3)))
    vals=[]
    for i,j,h in combinations_with_replacement(range(8),3):
        a,b,c=[12 if k==7 else k for k in (i,j,h)]
        for g in range(13):
            if min(a-g,b-g,c-g,12-a-b+g,12-b-c+g,12-c-a+g,a+b+c-g-10)<0:continue
            vals.append(f(i,j,h,g)+f(j,h,i,g)+f(h,i,j,g))
    require(len(vals)==120 and max(vals)<0)
    return max(vals)
def binary(W):
    require(W==dict(n=17,d=6,excluded=341,ordered=[360,0,60,0,1],tail=[1,5]))
    for d in [0,6,8,10,12,14,16]:
        t=18-2*d
        vals=[1,t]
        for k in range(1,4):vals.append(t*vals[-1]-k*(18-k+1)*vals[-2])
        require(sum(x*y for x,y in zip(vals,W['ordered']))=={0:92160,14:6144,16:30720}.get(d,0))
    require(17//3==5 and 1+3<6)
    require(341*(92160+5*6144)<360*341**2+60*18*17+18*17*16*15)
    require(340*2==680)
def fall(n,r):
    return C(n,r)*factorial(r)
@lru_cache(None)
def kernel(m,i,j,t,k):
    return Q(sum((-1)**a*C(k,a)*fall(i-t,a)*fall(j-t,a)*
        fall(t,k-a)*fall(m+t-i-j,k-a) for a in range(k+1)),factorial(k)**2)
def historic(W):
    n,d,w,U=W['key']
    require((n,d,w,U) in [(20,8,0,274),(19,6,0,1280),(23,8,11,1288),(22,10,10,72),(24,8,11,2142)])
    T=W['scale']
    require(type(T)==int and T>0)
    m=w or n
    R=list(range(0,m+1,1 if w else 2))
    A=[i for i in R if i==0 or (2*i if w else i)>=d]
    def val(i):return C(m,i)*(C(n-w,i) if w else 1)
    def pair(i):return (0,i,i,w-i if w else 0)
    coeff=defaultdict(lambda:Q(0))
    for i in A:coeff[pair(i)]+=1
    for e,k,l,I,F in W['blocks']:
        require(e in [0,1] and 0<=k<=m//2 and 0<=l<=((n-w)//2 if w else 0))
        require(all(i in (R if e else A) and k<=i<=m-k and (not w or l<=i<=n-w-l) for i in I))
        G=gram(F,len(I))
        for u,i in enumerate(I):
          for v,j in enumerate(I):
            if not G[u][v]:continue
            for t in range(max(i+j-m,0),min(i,j)+1):
              for s in (range(max(0,i+j-n+w),min(i,j)+1) if w else [0]):
                h=i+j-t-s if w else i+j-2*t
                if h not in A:continue
                z=Q(G[u][v],T*T)*kernel(m,i,j,t,k)
                if w:z*=kernel(n-w,i,j,s,l)
                if e:
                    # For a fixed pair at distance h count all eligible centres.
                    count=C(h,i-t)*C(m-h,t)
                    if w:
                        count=C(w-h,w-i-j+t)*C(h,j-t)*C(h,i-t)*C(n-w-h,t)
                    coeff[pair(h)]+=count*z
                if i in A and j in A:
                    key=(*sorted((i,j,h)),w-i-j+t if w else 0)
                    coeff[key]+=(-z if e else z)
    B=coeff.pop(pair(0))
    r=max([Q(0)]+[v for k,v in coeff.items() if k[0]])
    p=max([Q(0)]+[v for k,v in coeff.items() if not k[0]])
    # By heredity it suffices to exclude a subcode of size U+1.
    upper=B+U*p+U*(U-1)*r
    require(upper<U+1)
    return float(upper)
def verify(data):
    require(data['date']=='2026-12-13')
    for f in ['Andw','binary-1']:
        p=Path('logs/'+f+'.html')
        if p.is_file():
            require(hashlib.sha256(p.read_bytes()).hexdigest()==data['sha256'][f])
    binary(data['binary'])
    print('strict',strict(data['johnson']))
    print('polished',strict(data['polished']))
    for W in data['historic']:print(W['key'],historic(W))
    require(len(data['historic'])==len({tuple(W['key']) for W in data['historic']})==5)
    with open('deliverable/brouwer_sdp_updates_v1.csv') as f:
        rows=list(csv.reader(f))
    require(rows[1:]==[['2026-12-13','26','12','12','54','83','82','1','open','johnson']])
    if Path('logs/Andw.html').is_file():
        import re
        text=Path('logs/Andw.html').read_text(encoding='utf-8')
        sec=text.split('name="d12"')[1].split('</table>')[0]
        row=sec.split('<th>26</th>')[1].split('</tr>')[0]
        cell=re.findall('<td[^>]*>(.*?)</td>',row,re.S)[12-7]
        require(re.sub('<[^>]*>','',re.sub('<sup>.*?</sup>','',cell)).strip()=='54-83')
    print(Q.__module__,'OK')
def mutations(data):
    for name in ['johnson','polished']:
      for i in range(6):
        w=copy.deepcopy(data[name])
        w['L'][i][0][6]+=w['scale']*10**5
        try: strict(w)
        except ValueError:continue
        raise RuntimeError(i)
    for W in data['historic']:
        w=copy.deepcopy(W);w['blocks']=[]
        try: historic(w)
        except ValueError:continue
        raise RuntimeError('empty')
    w=copy.deepcopy(data['binary']);w['ordered'][2]=59
    try:binary(w)
    except ValueError:print('mutations rejected',13+len(data['historic']));return
    raise RuntimeError('binary')
if __name__=='__main__':
    data=json.loads(Path('deliverable/sdp_certs_v1.json').read_text())
    verify(data);mutations(data)
