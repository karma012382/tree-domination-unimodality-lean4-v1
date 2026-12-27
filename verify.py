#!/usr/bin/env python3
"""Integer cross-check from the paper's row equations. No generator imports."""
import argparse, ast, csv, hashlib, json, sys
from collections import Counter, defaultdict
from math import comb
from pathlib import Path

ROOT=Path(__file__).resolve().parent
PIN="5528231eeab40ff1ac9fd1833e8c7c3304ee070f7bc839e823264636c42dc6fc"
def require(test,why):
    if not test: raise ValueError(why)
def float_ops():
    bad=[]
    for node in ast.walk(ast.parse(Path(__file__).read_text())):
        if (isinstance(node,ast.Div) or
            isinstance(node,ast.Constant) and type(node.value).__name__ in ("float","complex") or
            isinstance(node,ast.Name) and node.id in ("float","complex","decimal","numpy","eval","exec")):
            bad.append(type(node).__name__)
    return len(bad)
def invalid(x):raise ValueError(("non-integral token",x))
def unique(pairs):
    d=dict(pairs)
    require(len(d)==len(pairs),"duplicate row name")
    return d
def read():
    data=ROOT.joinpath("gap9.jsonl").read_bytes()
    require(hashlib.sha256(data).hexdigest()==PIN,"certificate hash")
    return [json.loads(l,parse_float=invalid,parse_constant=invalid,object_pairs_hook=unique)
            for l in data.splitlines()]
def enum():
    keys=[]
    for n in range(29,78):
        for a in range(2,n):
            for j in range(a+2,n):
                c,t=2*j-n-1,n+1-j
                r=c+j-2*a
                if 2*a+9<=n<=2*(a+9) and c>=3 and 4<=r<18 and 3*t<r*(18-r):
                    keys.append((9,n,a,j))
    # Independent parametrization. 3t < 81 gives t <= 26, n=c+2t-1.
    inverse=set()
    for t in range(2,27):
        for r in range(4,18):
            if r*(18-r)<=3*t:continue
            for c in range(3,78):
                j,n=c+t,c+2*t-1
                twice=c+j-r
                if twice%2 or twice<4 or twice+4>2*j:continue
                if 29<=n<=77 and 9<=n-twice<=18:
                    inverse.add((9,n,twice//2,j))
    require(inverse==set(keys),"dual enumeration")
    return keys

def assess(record,trace=None,idx=None):
    key,p,K,mu=record
    require(type(key)==list and len(key)==4 and all(type(z)==int for z in key),"coordinate format")
    g,n,a,j=key
    require(g==9 and type(p)==int and p in (1,2,3) and type(K)==int and K>0,"depth or K")
    require(type(mu)==dict and all(type(v)==int and v!=0 for v in mu.values()),"multiplier type")
    G=a+g
    L=2*G-n
    first,last=max(a,j-p),min(n,j+p-1)
    sizes=range(first,last+1)
    N={i:[('N',i,x) for x in range(i+1) if 2*a<=i+x<=2*G and
                          (x or 2*(n+1-i)<=i)] for i in sizes}
    rho={v:K*(v[2]-(2*j-n-1)+2) if i==j-1 else 0 for i in sizes for v in N[i]}
    out=defaultdict(list)
    inc=defaultdict(list)
    for i in range(first+1,last+1):
        for u in N[i]:
            for v in N[i-1]:
                d=v[2]-u[2]
                if 0<=d<i-u[2]:
                    edge=('I',i,u[2],d)
                    out[u].append(edge)
                    inc[v].append(edge)
                    rho[edge]=0
    H=defaultdict(list)
    for h in range(first,min(n,last+L)+1):
        for m in range(L+1):
            if h-m>last or h-m<a:continue
            for w in range(h+1):
                if w+m<L or w+h<2*a or w+m>h or w+h+m>2*G:continue
                y=('Y',h,m,w)
                H[h].append(y)
                rho[y]=0
    require(all(v in rho for e in inc.values() for v in e),'incidence domain')
    visited=set()
    def row(label,terms):
        if label not in mu:return
        require(label not in visited,('double row',label))
        visited.add(label)
        value=mu[label]
        if label.split('.')[0] not in ('delete','extend','total','cnt'):
            require(value>0,('negative inequality',label))
        for v,c in terms:rho[v]-=value*c
    row('rise',[(v,1) for v in N[j]]+[(v,-1) for v in N[j-1]])
    for i in sizes:
        for u in N[i]:
            x=u[2]
            ix=f'{i}.{x}'
            if i>first:
                M=i-x
                A=max(0,3*a-i-2*x,2-x)
                row('delete.'+ix,[(z,1) for z in out[u]]+[(u,-M)])
                row('matched.'+ix,[(z,1) for z in out[u] if z[3]>0]+[(u,-2*A)])
                row('forest.'+ix,[(u,max(0,M-2))]+[(z,1-z[3]) for z in out[u] if z[3]>1])
            if i<last:
                e=2*G-i-x
                row('extend.'+ix,[(z,1) for z in inc[u]]+[(u,i-n)])
                row('unchanged.'+ix,[(u,2*e)]+[(z,-1) for z in inc[u] if z[3]==0])
                row('loss.'+ix,[(z,z[3]) for z in inc[u]]+[(u,e-x)])
        comp=[]
        for k in range(min(n-i,L)+1):
            for y in H[i+k]:
                _,h,m,w=y
                if m>=k:comp.append((y,comb(m,k),max(w,L-m+int(k!=0)),w+k))
            if f'swap.{i}.{k}' in mu:
                row(f'swap.{i}.{k}',[(y,(k+1)*comb(y[2],k+1)) for y in H[i+k+1]]+
                                     [(y,(y[2]-L)*comb(y[2],k)) for y in H[i+k]])
        row(f'total.{i}',[(y,c) for y,c,lo,hi in comp]+[(v,-1) for v in N[i]])
        for z in range(max(0,2*a-i),min(i,2*G-i)):
            if f'upper.{i}.{z}' in mu:
                row(f'upper.{i}.{z}',[(y,c) for y,c,lo,hi in comp if hi>z]+[(v,-1) for v in N[i] if v[2]>z])
            if f'lower.{i}.{z}' in mu:
                row(f'lower.{i}.{z}',[(y,c) for y,c,lo,hi in comp if lo<=z]+[(v,-1) for v in N[i] if v[2]<=z])
        if i<last:
            above=[(y,i+1-y[2]-y[3]) for y in H[i+1]]
            row(f'cnt.{i}',above+[(y,i-n) for y in H[i]])
            for m in range(L+1):
                if f'mono.{i}.{m}' in mu:
                    row(f'mono.{i}.{m}',[(y,c) for y,c in above if y[2]==m]+
                        [(y,i+L-m-n) for y in H[i] if y[2]==m])
        if i+2<=last:
            q=max(n-3*a+2,0)
            for z in range(max(0,2*a-i),2*G-i+1):
                if f'flat.{i}.{z}' in mu:
                    row(f'flat.{i}.{z}',[(v,c*(h+v[2]-2*a)-d)
                        for h,c,d in ((i,1,n-2*a),(i+1,3,2*q),(i+2,3,0)) for v in N[h] if v[2]<=z])
    require(visited==mu.keys(),('unknown row',mu.keys()-visited))
    if trace is not None:
        require(next(trace).strip()==f"V {idx} {n} {a} {j} {p}",('trace header',idx))
        # Paper equation numbers give a second decoding of Lean's row addresses.
        eqnos=dict(rise=14,delete=16,matched=17,forest=18,extend=19,unchanged=20,loss=21,
                   total=22,upper=23,lower=24,swap=25,cnt=26,mono=27,flat=28)
        table={0:K}
        for label,value in mu.items():
            name,*indices=label.split('.')
            eq=eqnos[name]
            tag=1 if eq==14 else eq-14
            if value<0: tag+=16
            i,z=(list(map(int,indices))+[0,0])[:2]
            require(0<=i<128 and 0<=z<64 and 0<tag<32,'row bounds')
            addr=((tag*128+i)*64+z)
            require(addr not in table,('alias',label))
            table[addr]=abs(value)
        for addr,value in sorted(table.items()):
            require(next(trace).strip()==f'R {addr} {value}',('multiplier',idx,addr))
        # Insertion order follows the three independent variable loops above.
        for v,c in rho.items():
            require(int(next(trace))==c,('residual',idx,v,c))
    stats=Counter(v[0] for v in rho)
    stats.update(dict(columns=len(rho),positive=sum(z>0 for z in rho.values()),
                  zero=sum(z==0 for z in rho.values()),negative=sum(z<0 for z in rho.values()),
                  multipliers=len(mu)))
    return stats

def check_keys(data,keys):
    require([tuple(r[0]) for r in data]==[v for v in keys if v[1]>=40],"missing, extra, or reordered candidate")
    require(Counter(d[1] for d in data)==Counter({1:262,2:196,3:2}),"depth counts")
    require([v[0][1:] for v in data if v[1]==3]==[[40,14,26],[41,14,26]],"depth 3 coordinates")


def manifest():
    listed = {}
    for line in ROOT.joinpath('SHA256SUMS.txt').read_text('utf8').splitlines():
        digest, path = line.split('  ', 1)
        if path in listed:
            raise ValueError('duplicate manifest entry')
        listed[path] = digest
    actual = {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
              for p in ROOT.rglob('*') if p.is_file()
              and not p.relative_to(ROOT).as_posix().startswith('.git/')
              and p.relative_to(ROOT).as_posix() not in {'.gitattributes', 'SHA256SUMS.txt'}}
    if actual != listed:
        raise ValueError('manifest mismatch')
    print('SHA256 checked', len(actual))

from math import lcm
def weights(case):
    g,n,a,j=case
    c=2*j-n-1
    r=c+j-2*a
    t=n+1-j
    b=2*g-r
    P=r*b-3*t
    q=max(2,(g+19)//20)
    if g<=16: ln,ld=3*(g-3),2*(g-2)
    else: ln,ld=g,8
    if 61*(g-3)>=2*g*g: tn,td=g-3,2*g
    else: tn,td=g,61
    assert g>=9 and P>=2 and P*td<=tn*b and 4*abs(r-g)<g and t>=25
    assert 2*a>=j and j-2>=a and j+1<=n
    # R is a common multiplier for all rational coefficients.
    R=lcm(td,ld*6*t*(t+1),*(t-2*e for e in range(1,5)))
    lam=ln*(R//ld)
    theta=tn*(R//td)
    B=(t-3+r-b)*R-theta
    assert B>=0
    z=2*a-j+q+2
    w=Counter(rise=t*B)
    w[f'flat.{j-2}.{z}']=lam
    gamma=lam*(g-q)//(t+1)
    def H(u):
        if u==0:return 2*lam*(g-q)//(3*t)
        if u<q:return lam*(g-7*q+6)//(2*t)
        if u<=q+1:return -(3*lam*u//t)
        return 0
    def kappa(e):return 2*e*(R//(t-2*e)) if e<=4 else 0
    for u in range(2*g+1):
        v=2*g-u
        x=2*a-j+u
        assert x>=0
        if u<=q:w[f'extend.{j-2}.{x+2}']-=gamma
        if u<=q-1:
            w[f'delete.{j-1}.{x+1}']+=gamma
            w[f'forest.{j-1}.{x+1}']+=gamma//(3 if u==0 else 2)
        w[f'extend.{j-1}.{x+1}']-=B+(x+1-c+2)*R+H(u)-kappa(v)
        if v<=4:w[f'unchanged.{j-1}.{x+1}']+=R+kappa(v)
        k=(H(min(u,q+1)) if u<=q+2 else 0)-kappa(v)
        mat=R if v>=4 else 0
        w[f'delete.{j}.{x}']+=B+(x-c+3)*R+k-mat
        w[f'matched.{j}.{x}']+=mat
    return t*R,{key:val for key,val in sorted(w.items()) if val}
def cases(g):
    for r in range(4,2*g):
        for t in range(2+r%2,(r*(2*g-r)-1)//3+1,2):
            for c in range(max(3,t+r-2*g-1,2+(r-t)//2),t+r-g):
                yield g,c+2*t-1,c+(t-r)//2,c+t
def check(cond,kind):
    if not cond:raise ValueError(kind)
class Poly:
    """Ascending coefficients. Every Poly used below has only integral coefficients."""
    def __init__(self,c):
        self.a=list(c) if isinstance(c,(list,tuple)) else ([c] if type(c) is int else c.a)
    def __add__(self,o):
        a,b=self.a,Poly(o).a;L=max(len(a),len(b))
        return Poly([i+j for i,j in zip(a+[0]*(L-len(a)),b+[0]*(L-len(b)))])
    __radd__=__add__
    def __mul__(self,o):
        a,b=self.a,Poly(o).a;l=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):l[i+j]+=x*y
        return Poly(l)
    __rmul__=__mul__
    def __neg__(self):return -1*self
    def __sub__(self,o):return self+-Poly(o)
    def __rsub__(self,o):return -self+o
def global_checks(flip):
    # Re-express each cleared polynomial at its left endpoint.
    x=Poly([0,1]); count=0
    def pos(label,p,strict=False):
        nonlocal count
        c=Poly(p).a
        check(min(c)>=0 and (not strict or c[0]>0),(label,c))
        count+=1
    g=x+9
    pos('delta linear',g*g-12*g+64,True)
    pos('delta quadratic',3*g*g-16*g+256,True)
    pos('t>=25',15*g*g-4*g+32-16*75,True)
    pos('t>=g^2/4',3*g*g-4*g+32,True)
    pos('2a>=j',13*g*g-60*g+48,True)
    pos('M<=3t/2 (g>=10)',(g+1)*(g+1)-10*(g+1))
    pos('P quadratic',3*2*61*61-3904,True)
    pos('H0+kappa',17*g-4*17-8*g)
    pos('H0+negative H',g*g-4*g-42)
    pos('v=4',2*g-6-12)
    pos('u<q small',16*g-135)
    pos('u<q large',64*g-27*g-216)
    pos('theta g/61 vs 2q/5',2*61-5*20,True)
    # Targets at u=2 and u=4 above 3+45/4 starting at 10, and g=9 separately.
    g=x+10
    pos('end2',6*(g*g-1)-57*g)
    pos('end4',7*g*g-11*g-6-57*g)
    pos('nine2',14*3*(81-1)-177*18)
    pos('nine4',14*(7*81-11*9-6)-177*36)
    g=x+17
    pos('M<=4t/3',g-15)
    pos('q<=2g/17 when q>2',40*g-17*g-340)
    pos('mid at q=2',61*(g-8)-32*g)
    pos('mid at q>2',61*(13*g-20)-640*g)
    pos('H0 large, theta linear',15*g*g-204*(g-3))
    pos('H0 large, theta quadratic',15*61-408)
    pos('q..q+2',144*g-408-119*g)
    pos('u mid volume at q=2',17*61-8*61-17*32,True)
    if flip:pos('changed endpoint g=17',144*g-408-120*g)
    return count
def reduced_columns(c,flip):
    """Directly check the depth-2 rows for all N,I on the actual x ranges.
    No Y rows have nonzero multipliers. No coefficient vectors from the solver."""
    g,n,a,j=c
    K,w=weights(c)
    if flip:w['rise']+=10**6*K
    B=2*g; C=2*j-n-1
    N=I=0
    for i in range(j-2,j+2):
        for x in range(max(0,2*a-i),min(i,2*a+B-i)+1):
            if not x and 3*i<2*n+2:continue
            N+=1
            def w0(s,i=i,x=x):return w.get(f'{s}.{i}.{x}',0)
            M=i-x
            v=2*a+B-i-x
            s=(int(i==j)-int(i==j-1))*w['rise']
            s+=-M*w0('delete')-2*max(0,3*a-i-2*x,2-x)*w0('matched')+max(0,M-2)*w0('forest')
            s+=(i-n)*w0('extend')+2*v*w0('unchanged')
            if i<=j:
                coef=[i+x-n,3*(i+x-2*a)-2*max(0,n-3*a+2),3*(i+x-2*a)][i-j+2]
                s+=sum(coef*w0('flat',j-2,z) for z in range(max(x,2*a-j+2),2*a+B-j+3))
            check(s<=K*(x-C+2)*int(i==j-1),('N',c,i,x))
            if i==j-2:continue
            for y in range(max(x,2*a-i+1),min(i-1,2*a+B-i+1)+1):
                if not y and 3*(i-1)<2*n+2:continue
                d=y-x;I+=1
                total=w0('delete')+w0('extend',i-1,y)
                if d:total+=w0('matched')-(d-1)*w0('forest')
                else:total-=w0('unchanged',i-1,y)
                check(total<=0,('I',c,i,x,d))
    return N,I
def samples():
    # Use r near g, largest admissible t and c, only for regression.
    for g in (9,17,20,27,28,32,40,41,60,61,64,80,120):
        for r in range(g-2,g+3):
            b=2*g-r
            t=(r*b-1)//3
            t-=(t-r)%2
            c=t+r-g-1
            n=2*t+c-1
            if 2*n<=2*g*g-g and 64*n<=63*g*g:continue
            yield (g,n,c+(t-r)//2,c+t)

def bound_tests():
    count=global_checks(False)
    ncols=icols=points=0
    for case in samples():
        n,i=reduced_columns(case,False)
        ncols+=n
        icols+=i
        points+=1
    window=[c for c in cases(10) if 40<=c[1]<=94]
    require(len(window)==905 and max(c[1] for c in window)==94,"gap ten")
    print("polynomial checks",count,"samples",points,"set columns",ncols,"incidences",icols,"gap10 candidates",len(window))

def verifier(force,trace=None):
    manifest()
    if not __debug__: raise ValueError("assertions required")
    bound_tests()
    count=float_ops()
    require(count==0,'floating operation')
    keys=enum()
    data=read()
    check_keys(data,keys)
    require(len(keys)==682 and len(data)==460,'count')
    if force:data[12][3]['rise']-=1
    expected=list(csv.DictReader(ROOT.joinpath('lean','index.tsv').open(),delimiter='\t'))
    require(len(expected)==len(data),'index length')
    table=list(csv.DictReader(ROOT.joinpath('orders.tsv').open(),delimiter='\t'))
    require(len(table)==49,'order table length')
    for n,r in enumerate(table,29):
        c=sum(k[1]==n for k in keys)
        require(int(r['n'])==n and int(r['screen13'])==c,'order row')
        if n>=40:
            chosen=[d for d in data if d[0][1]==n]
            depths=Counter(d[1] for d in chosen)
            require(tuple(int(r[k]) for k in ('p1_excluded','p2_excluded','p3plus_excluded','open'))==
                (depths[1],depths[2],depths[3],0),'order depths')
            pairs=','.join(f'{t[2]}/{t[3]}' for t,p,_,_ in chosen if p>=2) or '-'
            require(r['depth1_feasible_a_j']==pairs,'depth table')
    print('screen=682 prior=222 window=460 dual_diff=0 orders=49 depth=262/196/2')
    total=Counter()
    for idx,(rec,index) in enumerate(zip(data,expected)):
        s=assess(rec,trace,idx)
        total.update(s)
        require([int(index[k]) for k in ('idx','n','a','j','p','N','I','Y','size','multipliers')]==
            [idx,*rec[0][1:],rec[1],s['N'],s['I'],s['Y'],s['columns'],s['multipliers']],('index',idx))
        if rec[1]==3 or s['negative'] or idx in (0,1,459):
            print('key',rec[0][1:],'depth',rec[1],'columns',s['columns'],'negative',s['negative'])
    print(' '.join(f'{k}={total[k]}' for k in ('N','I','Y','columns','multipliers','positive','zero','negative')))
    require([total[k] for k in ('N','I','Y','columns','multipliers')]==[24876,175385,221795,422056,42345],"totals")
    if trace is not None:
        require(next(trace,None) is None,'extra trace data')
        print('LeanTrace K=460 multipliers=42345 residuals=422056 DIFFS=0')
    bad=total['negative']
    if not bad:require((total['positive'],total['zero'])==(247775,174281),'residual distribution')
    print(f'FloatOps={count} BAD={bad} EXIT={int(bad!=0)}')
    return int(bad!=0)
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--force-fail',action='store_true')
    p.add_argument('--lean-trace',type=Path)
    args=p.parse_args()
    try:
        if args.lean_trace:
            with args.lean_trace.open() as trace:sys.exit(verifier(args.force_fail, trace))
        sys.exit(verifier(args.force_fail))
    except Exception as e:
        print('FAIL',e,'FloatOps='+str(float_ops()),'BAD=1 EXIT=1')
        sys.exit(1)
