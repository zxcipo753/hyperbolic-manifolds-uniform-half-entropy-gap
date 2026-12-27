#!/usr/bin/env python3
"""Exact finite checks for the entropy gap manuscript, using Python 3.9+ and no packages.

This is not a mechanization of the analytic implications.  The giant
integers in (A) are represented by expressions and compared using smaller
bounds.  No floating point comparisons, files, downloads or random seeds.
"""
import argparse
from fractions import Fraction as Q
from itertools import product, combinations
from math import prod

if not __debug__:
    raise RuntimeError("Run without -O so that all checks are active.")


def expression(d):
    if d < 3:
        raise ValueError("d must be at least 3")
    n = d-1
    J = 128*n*n
    return (f"d={d}, n={n}, H=({10**6*n})^100, J={J}, b=2^J\n"
            "W=16^(6^J) * (2^100*(J+1)^4)^((6^J-1)/5)\n"
            f"P=(H*W*2^(10*b))^100, B=P^20, C=P^{100*(n+1)}\n"
            "G=P^(-C^5), eta=G^2, delta=G^4\n"
            f"K=({100*n}/delta)^2, N={n*n}*delta^(-10)\n"
            "epsilon=delta^21/(2*(2*K)^N)")


def dot(x,y):
    assert len(x)==len(y)
    return sum(a*b for a,b in zip(x,y))


def scale(a,x):
    return tuple(a*b for b in x)


def add(x,y):
    assert len(x)==len(y)
    return tuple(a+b for a,b in zip(x,y))


def sub(x,y):
    return add(x,scale(-1,y))


def norm2(x):
    return dot(x,x)


def transpose(A):
    return tuple(zip(*A))


def ident(n):
    return tuple(tuple(int(i==j) for i in range(n)) for j in range(n))


def mv(A,x):
    return tuple(dot(row,x) for row in A)


def mul(A,B):
    cols=transpose(B)
    return tuple(tuple(dot(row,col) for col in cols) for row in A)


def times(a,A):
    return tuple(scale(a,row) for row in A)


def plus(A,B):
    return tuple(add(x,y) for x,y in zip(A,B))


def minus(A,B):
    return plus(A,times(-1,B))


def outer(x,y):
    return tuple(scale(t,y) for t in x)


def flatten(A):
    return sum(A,())


def linear(cs,As):
    assert len(cs)==len(As)>0
    out=times(0,As[0])
    for c,A in zip(cs,As):
        out=plus(out,times(c,A))
    return out


def rref(A):
    a=[list(map(Q,row)) for row in A]
    piv=[]
    d=Q(1)
    for j in range(len(a[0])):
        i=len(piv)
        p=next((p for p in range(i,len(a)) if a[p][j]),None)
        if p is None:
            continue
        if i!=p:
            a[i],a[p]=a[p],a[i]
            d=-d
        v=a[i][j]
        d*=v
        a[i]=[t/v for t in a[i]]
        for k in range(len(a)):
            if k!=i and a[k][j]:
                a[k]=list(sub(a[k],scale(a[k][j],a[i])))
        piv.append(j)
    return a,piv,d


def det(A):
    assert len(A)==len(A[0])
    _,p,d=rref(A)
    return d if len(p)==len(A) else Q(0)


def inverse(A):
    n=len(A)
    mat,p,_=rref([a+b for a,b in zip(A,ident(n))])
    assert p==list(range(n))
    return tuple(tuple(row[n:]) for row in mat)


def refl(x):
    return minus(ident(len(x)),times(Q(2,norm2(x)),outer(x,x)))


def inversion(x):
    return scale(Q(1,norm2(x)),x)


def stereo(x):
    # inverse stereographic projection
    a=Q(1,1+norm2(x))
    return scale(2*a,x)+(1-2*a,)


def mixed(v,w=1):
    return times(Q(-w,norm2(v)),refl(v))


def parameter(x,y,z,length):
    v=sub(y,z)
    assert length**2==norm2(v)
    return scale(length,mv(refl(v),sub(inversion(sub(x,z)),inversion(v))))


def pairmap(x,y,z):
    return mul(inverse(mixed(sub(x,y),3)),mixed(sub(x,z),3))


def geometry():
    # Hyperboloid law of cosines for equal-length rays.
    for a in (Q(3,2),Q(7,4),Q(11,2)):
        ch,sh=(a+1/a)/2,(a-1/a)/2
        for c in [Q(-1),Q(0),Q(3,5),Q(24,25)]:
            assert ch*ch-sh*sh*c-1==2*sh*sh*((1-c)/2)
    noncomm=0
    for n in range(2,9):
        I=ident(n)
        for t in range(1,5):
            v=(3,4)+(0,)*(n-2)
            z=tuple(Q(i-3,7) for i in range(n))
            y=add(z,v)
            x=tuple(Q(21+i*t,3+i) for i in range(n))
            xp=add(x,tuple(Q(2*i+3,5+t) for i in range(n)))
            for b in [x,xp,add(z,scale(3,v))]:
                R=refl(b)
                assert mul(R,R)==I and transpose(R)==R and det(R)==-1
                T=parameter(b,y,z,5)
                assert norm2(T)==norm2(sub(b,y))/norm2(sub(b,z))
                back=add(z,scale(5,mv(refl(v),inversion(sub(T,scale(Q(1,5),v))))))
                assert back==b
                assert pairmap(b,y,z)==times(norm2(T),mul(refl(T),refl(v)))
                # Gradient difference and chord factor in squared form.
                assert norm2(sub(inversion(sub(b,y)),inversion(sub(b,z))))*norm2(sub(b,y))*norm2(sub(b,z))==norm2(v)
                assert norm2(sub(stereo(b),stereo(y)))*(1+norm2(b))*(1+norm2(y))==4*norm2(sub(b,y))
            T,Tp=[parameter(b,y,z,5) for b in [x,xp]]
            assert norm2(sub(T,Tp))*norm2(sub(x,z))*norm2(sub(xp,z))==25*norm2(sub(x,xp))
            L,Lp=[pairmap(b,y,z) for b in [x,xp]]
            Z=mul(L,inverse(Lp))
            assert Z==times(norm2(T)/norm2(Tp),mul(refl(T),refl(Tp)))
            noncomm+=int(Z!=mul(inverse(Lp),L))
            # Three-cover graph expression. Reversing the order is unsafe.
            u,b,aa,bb=x,xp,y,z
            assert sub(u,mv(Z,b))==sub(sub(add(aa,mv(L,bb)),sub(aa,u)),mv(Z,add(mv(Lp,bb),b)))
            # Derivative of w v/|v|^2 in a negative direction, by quotient rule.
            hess=mixed(x,7)
            for e in I:
                assert mv(hess,e)==scale(Q(7,norm2(x)**2),sub(scale(2*dot(e,x),x),scale(norm2(x),e)))
            for k in range(1,n+1):
                p=x[:k]
                cc=tuple(row[:k] for row in hess[:k])
                lam=7*(norm2(p)-norm2(x[k:]))/norm2(x)**2
                assert mv(cc,p)==scale(lam,p)
                assert det(cc)==lam*(-7/norm2(x))**(k-1)
    assert noncomm>=20
    # A round sphere through 0 and (1,0,0) with center (1/2,1/2,0).
    # After the inversion its span has first and second coordinates equal.
    y,z=(1,0,0),(0,0,0)
    for t in (Q(1,2),Q(2),Q(5,3)):
        a=(1,t,t+1)
        x=scale((1+t)/norm2(a),a)
        assert norm2(x)==x[0]+x[1]
        T=parameter(x,y,z,1)
        assert T[0]==T[1]
    # Tangency really can cost a square root.
    for t in (Q(1,8),Q(1,64)):
        u=stereo((t,))
        assert u[0]**2==(1+u[1])*(1-u[1])
    return noncomm


def exterior():
    for m in range(2,8):
        I=ident(m)
        e=I[0]
        skew=[]
        for i in range(1,m):
            u=add(scale(Q(12,13),e),scale(Q(5,13),I[i]))
            O=mul(refl(u),refl(e))
            J=minus(outer(I[i],e),outer(e,I[i]))
            skew.append(J)
            assert minus(O,transpose(O))==times(4*dot(u,e)*Q(5,13),J)
            assert times(-1,mul(J,J))==plus(outer(I[i],I[i]),outer(e,e))
            # Recover the inverse from a polynomial, by the minimal polynomial
            # dividing (x-1)(x^2 - 2*cos(2a)*x + 1).
            c=2*dot(u,e)**2-1
            assert transpose(O)==linear([1,-(1+2*c),1+2*c],[mul(O,O),O,I])
        for i,j in product(range(m-1),repeat=2):
            if i==j:
                continue
            X=times(-1,mul(skew[i],skew[j]))
            assert X==outer(I[i+1],I[j+1])
            assert mul(X,transpose(X))==outer(I[i+1],I[i+1])
            assert mul(X,skew[j])==outer(I[i+1],e)
            assert times(-1,mul(skew[j],transpose(X)))==outer(e,I[i+1])
        # Equal dilation differences, including a common normal complement.
        rows=[]
        for i in range(1,m):
            u=add(scale(Q(24,25),e),scale(Q(7,25),I[i]))
            D=minus(refl(u),refl(e))
            assert mul(D,D)==times(4*Q(7,25)**2,plus(outer(e,e),outer(I[i],I[i])))
            rows.extend(transpose(mul(D,refl(e))))
            lift=lambda a:a+(0,)*m
            F=minus(refl(lift(u)),refl(lift(e)))
            assert all(not any(row) for row in F[m:])
            assert all(not any(row[m:]) for row in F)
        assert len(rref(rows)[1])==m
        assert (m-1)*m-(m*(m-1)-m)==m
        if m==2:
            # Multiplication by (cos(t)+i sin(t))^2.
            a,b=u
            assert mul(refl(u),refl(e))==((a*a-b*b,-2*a*b),(2*a*b,a*a-b*b))
    assert refl((7,))==((-1,),)
    # Degeneracy of ambient irreducibility already in R^3.
    assert mv(mul(refl((12,5,0)),refl((1,0,0))),(0,0,1))==(0,0,1)


def alternate(xs,ys):
    # Signed sum over permutations, via the last selected index in a subset.
    k=len(xs)
    assert len(ys)==k+1
    dp={0:ys[0]}
    for mask in range(1,1<<k):
        count=bin(mask).count('1')
        s=times(0,ys[0])
        for i,x in enumerate(xs):
            if mask&(1<<i):
                inv=bin(mask>>(i+1)).count('1')
                term=mul(dp[mask^(1<<i)],x)
                s=plus(s,term) if inv%2==0 else minus(s,term)
        dp[mask]=mul(s,ys[count])
    return dp[(1<<k)-1]


def matrix_elimination():
    # A noncommuting family in dimension three. Integer scaled rotations.
    m=3
    I=ident(m)
    units=[outer(a,b) for a in I for b in I]
    seeds=[I]+[times(5,mul(refl(a),refl(I[0]))) for a in [(2,1,0),(2,0,1)]]
    seeds=[tuple(tuple(int(z) for z in row) for row in M) for M in seeds]
    words=seeds[:]
    for _ in range(4*m):
        words=words+[mul(x,y) for x in words for y in seeds[1:]]
        piv=rref(transpose([flatten(M) for M in words]))[1]
        words=[words[i] for i in piv]
        if len(words)==9:
            break
    A=transpose([flatten(M) for M in words])
    assert det(A)
    # Unit interleavers select one ordered string, summed over diagonals.
    ij=list(product(range(m),repeat=2))
    G=times(0,I)
    for p in range(m):
        Y=[outer(I[p],I[ij[0][0]])]
        Y.extend(outer(I[b],I[c]) for (a,b),(c,d) in zip(ij,ij[1:]))
        Y.append(outer(I[ij[-1][1]],I[p]))
        G=plus(G,alternate(words,Y))
    assert G==times(det(A),I)
    # An actual integer-grid evaluation with a non-scalar result.
    Y=[linear([((j+3)*(i*i+5)+i*j*j+3*i+j)%17 for i in range(9)],words) for j in range(10)]
    G=alternate(words,Y)
    assert det(G) and mul(G,words[1])!=mul(words[1],G)
    X=((3,5,7),(2,3,-4),(1,-6,1))
    alpha=mv(inverse(A),flatten(X))
    assert linear(alpha,words)==X
    slots=[]
    for i in range(9):
        replaced=words.copy()
        replaced[i]=X
        slot=alternate(replaced,Y)
        assert slot==times(alpha[i],G)
        slots.append(slot)
    # Clearing one denominator across products of different degrees.
    q=alpha[1]-alpha[2]
    assert q
    p=alpha[0]-alpha[3]
    qG=minus(slots[1],slots[2])
    pG=minus(slots[0],slots[3])
    L=words[1]
    scalar=(p/q)**2-3*p/q+2
    expansion=linear([1,-3,2],[mul(pG,pG),mul(pG,qG),mul(qG,qG)])
    assert mul(expansion,L)==times(scalar*q*q,mul(mul(G,G),L))
    assert mul(expansion,L)!=mul(L,expansion)
    # Cauchy-Binet in the directional evaluation map.
    v=(2,3,-1)
    cols=[mv(M,v) for M in words]
    F=transpose(cols)
    assert det(mul(F,transpose(F)))==sum(det(c)**2 for c in combinations(cols,m))>0
    # One dimension of the interpolation grid suffices to test the formula.
    for d in [2,5,12,30]:
        for t in (Q(-7,4),Q(39,2)):
            P=lambda x:x**d-7*x+2
            assert sum(P(i)*prod((t-j)/(i-j) for j in range(d+1) if i!=j) for i in range(d+1))==P(t)
    return det(G)


def stationary_examples():
    # Exact path couplings. Across both start positions and complement,
    # the complementary reversal gives equality at every grid time.
    for n in range(2,10):
        raw=[0,n,1,n-1,n,n//2,0,1]
        words=[]
        for w in (raw,[n-t for t in raw]):
            words.extend(w[i:]+w[:i] for i in range(len(w)))
        mean=lambda a:Q(sum(a),len(a))
        slopes=lambda v,t: mean(v[:t])
        energy=lambda t:mean([slopes(v,t)**2 for v in words])
        for k in [1,2,4]:
            assert energy(k)>=energy(2*k)
            assert energy(k)-energy(2*k)==mean([(slopes(v,k)-slopes(v,2*k))**2 for v in words])
        for k in (1,2,4,8):
            for v in words:
                p=slopes(v,8)
                inc=[mean(v[i:i+k]) for i in range(0,8,k)]
                assert mean([(x-p)**2 for x in inc])==mean([x*x for x in inc])-p*p
                assert max(abs(sum(v[:i])-i*p) for i in range(0,9,k))<=k*sum(abs(x-p) for x in inc)
        for v in words:
            for e in (Q(0),Q(1,1000)):
                g=[(1-e)*(n-x)+e*n for x in reversed(v)]
                exc=sum(g)+sum(v)-8*n
                for i in range(9):
                    A=sum(g[:i])+sum(v[8-i:])-n*i
                    B=sum(v[:8-i])+sum(g[i:])-n*(8-i)
                    assert min(A,B)>=0 and A+B==exc
                for a,b in combinations(range(9),2):
                    # Defect in M_b W s^n, in additive units.
                    assert abs(sum(v[a:b])+sum(g[8-b:8-a])-n*(b-a))<=exc
        # Sharp small model: changes at scale 2t cost energy.
        assert mean([slopes(v,1) for v in words])==Q(n,2)
        assert energy(1)>energy(2)
    # Weighted Hall inequalities, including a nontrivial zero pattern.
    A=refl((1,2,2))
    b=(Q(2,3),Q(-2,3),Q(1,3))
    for A in (A,refl((1,2,0)),mul(refl((0,1,3)),refl((1,2,0)))):
        u=mv(A,b)
        assert norm2(b)==norm2(u)==1
        for mask in range(8):
            rows=[i for i in range(3) if mask>>i&1]
            neighbors={j for i in rows for j in range(3) if A[i][j]}
            assert sum(u[i]**2 for i in rows)<=sum(b[j]**2 for j in neighbors)


def additive_examples():
    # Projection gives prefix, not suffix growth. One fine projected
    # point per fine bin, but only one point per full coarse square.
    for b in [2,3,7,12]:
        U=[(i,i%b) for i in range(b*b)]
        assert len({x for x,y in U})==b*b
        assert len({(x//b,y) for x,y in U})==len(U)
        assert len({x//b for x,y in U})==b
    # Triangle, minimizing-set lemma, three-edge and scalar identities.
    sets=[set(c) for j in (1,2,3,4) for c in combinations(range(4),j)]
    diff=lambda a,b:{i-j for i in a for j in b}
    total=lambda a,b:{i+j for i in a for j in b}
    for a,b,c in product(sets,repeat=3):
        assert len(diff(a,c))*len(b)<=len(diff(a,b))*len(diff(b,c))
        A=min((s for s in sets if s<=a),key=lambda s:Q(len(diff(s,c)),len(s)))
        assert len(total(diff(A,c),b))*len(A)<=len(diff(A,c))*len(total(A,b))
    for u,v,r,t in product(range(-1,2),repeat=4):
        for L in [-3,2,5]:
            assert (u+L*t)-(r+L*t)+(r+L*v)==u+L*v
    # Finite signed coefficient elimination on the real and complex fields.
    def cm(x,y):
        a,b=x
        c,d=y
        return (a*c-b*d,a*d+b*c)
    def csum(z):
        return tuple(map(sum,zip(*z)))
    for imag in [Q(0),Q(1,100),Q(2)]:
        x=[(Q(-1),imag),(Q(3),2*imag),(Q(-2),-imag)]
        v=[(Q(1),imag),(Q(1,3),-imag),(Q(-1),Q(0))]
        w=[(Q(2),imag),(Q(-3),imag)]
        w.append(csum(cm(a,b) for a,b in zip(v,w)))
        assert csum(cm(a,b) for a,b in zip(v,w))==(0,0)
        left=cm(w[-1],csum(cm(a,b) for a,b in zip(v,x)))
        right=csum(cm(v[i],sub(cm(w[-1],x[i]),cm(w[i],x[-1]))) for i in (0,1))
        assert left==right
    # Homogeneous linear projection of products with a common fiber.
    U=list(product(range(4),range(3)))
    for Z in (1,-1,2):
        out={x-Z*u for x,y in U for u,v in U}
        full={(x-Z*u+a,y-Z*v+b) for (x,y),(u,v),(a,b) in product(U,repeat=3)}
        assert len(out)*3<=len(full)


def exponents():
    # The bounds on logarithmic scales are affine, so include endpoints.
    for i in range(1,17):
        l=Q(i,64)
        for a in [2*l,1-2*l,(1-l)/2]:
            b=a+l
            dx=1-b
            assert 2*a>=b and dx>=l and 2*dx+a>=1
            assert dx+l==1-a and a+dx==1-l
            for n in [2,3,4,7,12]:
                for growth in [0,l*n,Q(n,2)*l]:
                    for err in [0,Q(1,10**5),-Q(1,10**5)]:
                        W=l*n-growth+err
                        assert n*(1-a)-W==n*dx+growth-err
        theta=l/16
        R=Q(1,2)-theta
        S=1-R
        W=S+theta
        if l<=Q(1,16):
            assert 2*l<=R and R+2*l<=1
        assert 2*R+l/4-1==2*theta
        assert 3*R-1==Q(1,2)-3*theta>theta
        assert S-R==2*theta and R+l/4>S
        assert 3*R/2+S-W/2-2*R==theta/2
        assert l/2-l/8-l/16==5*l/16>l/4
        assert l-l/8==7*l/8>l/2
        assert 2-(Q(1,8)+Q(1,2))==Q(11,8)>Q(9,8)
    for j in [1,2]:
        assert 2**j*Q(8,8-j)*2**j<=32
        assert Q(1,128*2**j)>Q(1,2**20)
    assert Q(1,20)-Q(1,2000)>0 and Q(1,10)+Q(1,1000)<1
    assert 128*Q(1,16)==8
    for n in range(2,41):
        for k in range((n+1)//2,n+1):
            q0=32*(n+1)
            assert Q(q0,8)>k
            if 2*k==n:
                continue
            c=n-k+Q(1,4)
            assert Q(n,2)-Q(1,8)-c>=Q(1,8)
            assert k-c>=Q(3,4)
            step=Q(1,100*n*n)
            err=step/(100*n)
            assert (k-c)/(8*n)-err>n*step
            assert k-c-err-c/(8*n)>n*step
            assert 5*n*Q(1,10**10*n)+(1/step+1)*err<Q(1,8)
        for p in [Q(n,2)-Q(1,8),Q(n,2),Q(n,2)+Q(1,100),Q(n)-Q(1,10),Q(n)]:
            eta=Q(1,100)
            if n%2==0 and p<Q(n,2)+eta:
                continue
            k=-(-(p-eta/2)//1)
            assert n<2*k<=2*n and k-1+eta/2<=p<=k+Q(1,8)
    # Directional multiplicities and the normal-cancellation volume exponent.
    for k in range(2,40):
        b=k*(k-1)
        assert (k-1)*k-(b-k)==k
        assert Q(k,2)>=Q(1,8)
    # Small angular losses are strictly below the available strip exponent.
    assert 2*Q(1,16)<Q(1,2) and Q(1,8)+Q(1,16)<Q(1,2)



def allowance_ledger():
    """Check exponent bookkeeping without constructing W_J, P, or C.

    Besides finite dimension checks, a few inequalities below use the
    monotonicity of positive inverse powers with declared lower bounds.
    """
    assert 6**0==1
    for i in range(100):
        assert (6**i-1)%5==0
        assert (6**(i+1)-1)//5==6*((6**i-1)//5)+1
    # Interleaver count m*l!*(l*b0)^(l+1) in base 2 is at most
    # m+l^2+(l+1)(l+b0) < 32*n^5 <= 2^(5+5n) <= b.
    # 2^j >= j, and 4*6^J > 3*4^J = 3*b^2.
    for n in list(range(2,81))+[128,1000,10**5]:
        H=(10**6*n)**100
        L0=10**6*(n+1)**4
        L1=100*(n+1)
        J=128*n*n
        assert 32+36+12*n+1<L1
        assert 12-4*L1 < -L1 and 10-2*L1 < -L1
        assert 2*L1+8+1<=3*L1 and 4-4*L1 < -3*L1
        assert max((n+5)*L1,4+(n+4)*L1+2)<L0
        assert 2+1-8==-5 and 3+1-400//2 < -9
        assert 6+2*8+4<28 and 40-2>28 and 28+2<32
        assert 9+2<12 and 400<H
        assert 40-2-2>30 and 30-10==20 and 40+9==49
        assert 49+3<54 and 2*54+8<118 and 1+118+54+12<300
        assert (300+4+2)*(3+2)*2+4<10**4
        assert max(400*n+20*L0+5,10**4*L0+4*L0+10,40+20*L0+2)<H//10
        l=n*n
        b0=n*(l+1)
        assert n+l*l+(l+1)*(l+b0)<32*n**5
        assert 5+5*n<J
        assert 4*l*n+4*b0+51*H<100*H
        assert 100*(n+1)**4<H and 4*n*(2*n*n+1)+4*n<100*(n+1)**4
        assert 128*l==J and 32*(n+1)*n*n<H
        assert 2**50*(J+1)**3>2**20*(128*J)**2
        assert 200*2**50*(J+1)**3<=2**100*(J+1)**4
        assert 52*2<=200 and 2*(52+12)<=200 and 2*22<=200
        assert 16*(2+Q(1,4))<50 and 16*2<50
        # C=P^c. Comparing exponents proves L_* >= sqrt(C)*alpha.
        c=100*(n+1)
        assert c//2-20*n>=1 and c//2>10
        assert 2*c>6+6 and 4*c-20*n>30
        # Compare ratios using P>=H^100>=H^3. All inequalities below
        # only improve as P increases for fixed n after division.
        # Use a weaker H for these ratios after substituting p=H^3.
        # Positive terms on the loss side divided by the target then
        # decrease with H. This avoids arithmetic on giant powers.
        assert H>10**5*(n+1)*L0
        H=10**5*(n+1)*L0
        p=H**3
        assert 5*n*H<p and H**2+2*H+9<p*p and H**2<p
        assert (Q((p*(1+H)+H+2)*p*8,p**30)+Q(n,p**19))<Q(1,4)
        assert p**30>800*(n+1)*(H**3+4)
        assert p**20>H+5 and p>n*(H+5)
        assert p*((1+H)+p)+H<p**4
        assert p**6*10000*n**3<p**12
        assert 5*n*Q(1,p**2)+Q(2,100*n)<Q(1,8)
        assert (n-1)*p**5+3*n*p+1<p**6
        assert 2+p**2+p**6+2<p**7
        assert 1+p**7+4*L0<p**8
        assert 10*H<p**40 and 4*p**9+20<p**11
        assert 2+p**11-p**12 < -18 and p**12+3<p**15
        assert p**8+4*L0<p**9
        assert Q(16,p**7)+Q(2*p+2,p**40)<Q(1,8)
        assert Q(1,8)-Q(H,p**40)>Q(1,10)
        assert 8*p**32>=80 and Q(17,p**60)<Q(1,32)
        assert 4*Q(1,p**60)<Q(1,32)
        # C>=P>=p, so C^5-1000*C^2 >= C^2 for C>=p.
        assert p**3>1001 and p**2>60+2*c
        assert 2+15*10*p**2+10<1000*p**2
        assert 2*c+60< p**2 and 4*Q(1,p**60)<Q(1,p**40)
        # Gamma=P^(-C^5) <= P^(-60-2*c), hence delta/eta=Gamma^2.
        assert 2*(60+2*c)>=4*c+1 and 60+2*c>=4*c//2+1
        assert 60+2*c>=c+1 and p>1000*n
        g=Q(1,p)
        # Bounds after dividing probabilities by delta and Gamma.
        assert 6*g**3+Q(4,10000*n)+4*g**18+2000*g**18<10
        assert 10*n*g<Q(1,8)
        assert 2*(2*(g+10*n*g**3)+n*g**3)+2000*g**79<1
    # Write A=H W_J 2^(10b). L2<=W_J^2<=A^2, L3<=A,
    # n,H,b<=A, and P^(1/2)=A^50. Divide cost by q.
    A=10
    assert 2*A*(A*A+2)*(A+1)+100*A**3+2<A**50
    assert A*A**50+6*A+1<A**100
    # Direct finite initial elimination steps including shift counts.
    for J in (512,1152,2048):
        w=16
        for i in range(4):
            h=2**50*(J+1)**3*w*w
            wp=2**100*(J+1)**4*w**6
            assert (h+1)**3>2**20*(128*J*w*h)**2
            assert (h+1)**2>2**20*(128*J*w*h)
            assert wp>=200*h*w*w
            w=wp
    # Explicit scale indexing on scaled-down inputs only.
    for n in (2,3,4):
        delta=Q(1,16)
        K=(100*n/delta)**2
        N=n*n*delta**-10
        assert K.denominator==N.denominator==1 and n*n/N==delta**10
        z=delta/2
        for _ in range(12):
            nxt=z/(2*K)
            assert 2*n/K==delta**2/(5000*n) and 2*nxt==z/K
            z=nxt
        assert z*delta**20==delta**21/(2*(2*K)**12)
    # Read off the last shortened overlap step from rational ceilings.
    for C in (8,12,21,37,100,317):
        l=Q(1,C*C)
        target=Q(1,2)-l/16
        steps=-(-((target-2*l)/(l/8))//1)
        assert 1+steps<=5*C*C
        assert 0<target-(2*l+(steps-1)*l/8)<=l/8
        assert 2*l<=target and target+2*l<=1



def universal_comparisons():
    """Monomial upper bounds for the major dimension-uniform comparisons.

    A tuple (a,i,j,k,l) means a*X^i*H^j*P^k*C^l, X=n+1>=3.
    Negative powers are reduced using C>=P^300, P>=H^3 and
    H>=10^11 X^5. The last inequality follows from X<=2n.
    To avoid huge rationals, cap negative exponents only after moving
    to the next smaller base. A positive exponent at a reduction is
    an error. Each bound applies simultaneously for all n>=2.
    """
    assert (10**6)**100>10**11*2**5
    assert 100*3==300 and 100>=3
    counts=[]
    def check(target,*terms):
        s=Q(0)
        for a,i,j,k,l in terms:
            assert a>=0 and l<=0
            k+=300*l
            assert k<=0
            j+=3*k
            assert j<=0
            i+=5*j
            assert i<=0
            s+=Q(a,10**(-11*max(-30,j))*3**(-max(-100,i)))
        assert s<target,(s,target,terms)
        counts.append(1)
    # For normalization by W, log2 W >= 4*6^J > 3*4^J by
    # induction.  log2 of the number of terms for G is bounded
    # by X+X^4+6X^5 <= 8X^5 and X<=2^n.
    assert 4>3 and 6>4
    # (10), with z<=delta/2 and delta=Gamma^4.
    # Divide the exceptional mass by delta, then bound Gamma<=1/P.
    check(10,(6,0,0,-12,0),(Q(4,10000),0,0,0,0),(2004,0,0,-72,0))
    check(Q(1,8),(10,1,0,-4,0))
    check(1,(4,0,0,-1,0),(42,1,0,-3,0),(2000,0,0,-79,0))
    # Gamma<=C^-10 since C^5>10*100X. Verify using C>=P^300.
    check(1,(1000,1,0,0,-5))
    check(1,(2,0,0,0,-16))    # 2*delta*C^4/eta
    check(1,(8,0,0,0,-6))     # 8*Gamma*C^4
    # Paired moment, representatives and coarser-scale transfers.
    check(Q(1,10),(10005*10**6,4,-1,0,0),(405,1,-1,0,0))
    check(1,(1,0,2,-1,0),(2,0,1,-1,0),(10,0,0,-1,0))
    # L_*/z >= C^(-1/2) >= C^-1, with 1/8 absorbed by
    # P^(50(n+1)-20n)>=P^50. Thus beta/lambda<=P/C^3.
    check(1,(8,0,0,-50,0))
    check(Q(1,4),(2,0,1,2,-3),(3,0,1,1,-3),(1,1,0,-19,0))
    check(1,(100,1,3,0,-3),(400,1,0,0,-3))
    check(1,(100,0,0,10,-3))
    # Reuse, continuation, and cost over all restarts.
    check(1,(1,1,1,-1,0),(5,1,0,-1,0))
    check(1,(1,0,1,-3,0),(2,0,0,-3,0),(1,0,0,-2,0),(1,0,1,-4,0))
    check(1,(1,0,0,22,-2))
    check(1,(10000,3,0,6,-2))
    check(Q(1,8),(5,1,0,0,-2),(101,2,0,6,-2))
    # Normal widths, line strips and selection.
    check(1,(5,1,1,-1,0))
    check(1,(1,1,0,-1,0),(3,1,0,-5,0),(1,0,0,-6,0))
    check(1,(1,0,0,-5,0),(1,0,0,-1,0),(4,0,0,-7,0))
    check(1,(1,0,0,-1,0),(4*10**6,4,0,-8,0))
    check(Q(1,40),(1,0,1,-40,0))
    check(Q(1,8),(16,0,0,-7,0),(2,0,0,-39,0),(2,0,0,-40,0))
    check(1,(4,0,0,-2,0),(20,0,0,-11,0))
    check(1,(1,0,0,-1,0),(20,0,0,-12,0))
    check(1,(1,0,0,-3,0),(3,0,0,-15,0))
    # Full loss schedule including sqrt(h) estimates.
    check(1000,(150,0,0,0,0),(12,0,0,0,-2))
    check(1,(1000,0,0,0,-3),(60,0,0,0,-5),(200,1,0,0,-5))
    check(1,(4,0,0,-20,0))
    check(Q(1,32),(5,0,0,-60,0))
    check(Q(1,32),(17,0,0,-60,0))
    return len(counts)



def oscillatory_checks():
    # Rational bounds on the logarithm of a cross ratio by the atanh series.
    # log(t)/2 = sum z^(2i+1)/(2i+1), z=(t-1)/(t+1).
    rectangles=0
    for k in (1,2,3,4):
        for b in (16,32,128,256):
            R=Q(1,b)
            nh=R*R
            v=(Q(2),)+(Q(0),)*(k-1)+(R,)+(Q(0),)*(k-1)
            dx=tuple((-1)**i*R/(i+2) for i in range(k))+(nh,)+(0,)*(k-1)
            dy=tuple(R/(2*i+1) for i in range(k))+(-nh,)+(0,)*(k-1)
            ratio=norm2(add(v,sub(dx,dy)))*norm2(v)/(norm2(add(v,dx))*norm2(sub(v,dy)))
            z=(ratio-1)/(ratio+1)
            assert abs(z)<Q(1,10)
            mid=sum(z**(2*i+1)/(2*i+1) for i in range(6))
            bound=abs(z)**13/(13*(1-z*z))
            mixed_value=dot(dx,mv(mixed(v),dy))
            tangential=dot(dx[:k],mv(tuple(row[:k] for row in mixed(v)[:k]),dy[:k]))
            assert abs(mid-mixed_value)+bound<10*R**3
            assert abs(mid-tangential)+bound<10*(R**3+nh*R)
            rectangles+=1
    # Exact Fourier identity for a nonconstant cutoff on (Z/4)^k,
    # in Gaussian integers. Use an asymmetric, invertible coefficient map.
    roots=((1,0),(0,1),(-1,0),(0,-1))
    def multiply(x,y):
        return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]
    def conjugate(x):
        return x[0],-x[1]
    def sumz(seq):
        return tuple(map(sum,zip(*seq)))
    for k in (1,2,3):
        I=ident(k)
        C=tuple(tuple(I[i][j]+(j==i+1) for j in range(k)) for i in range(k))
        grid=list(product(range(4),repeat=k))
        Y=grid[::3]
        co={y:(1+y[0],y[-1]-1) for y in Y}
        chi={t:2+t[0]+t[-1] for t in grid}
        phase=lambda t,y:roots[dot(t,mv(C,y))%4]
        HH={t:sumz(multiply(co[y],phase(t,y)) for y in Y) for t in grid}
        ft={v:sumz(scale(chi[t],roots[-dot(t,v)%4]) for t in grid) for v in grid}
        lhs=sum(chi[t]*norm2(HH[t]) for t in grid)
        rhs=sumz(multiply(multiply(co[y],conjugate(co[z])),
                         ft[tuple(x%4 for x in mv(C,sub(z,y)))]) for y in Y for z in Y)
        assert rhs==(lhs,0)
        assert sum(map(norm2,HH.values()))==len(grid)*sum(map(norm2,co.values()))
    return rectangles


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--dimension',type=int,help="print a compact exact expression")
    options=p.parse_args()
    if options.dimension is not None:
        print(expression(options.dimension))
    print("Reversed pivot products rejected in",geometry(),"asymmetric tests.")
    exterior()
    print("Reflection blocks, inversion, sphere and Hessian identities passed.")
    d=matrix_elimination()
    print("Integer interleavers, alternating slots and common factor passed.")
    print("Nonzero determinant on the 3-dimensional grid has",len(str(abs(d))),"digits.")
    stationary_examples()
    additive_examples()
    print("Finite path, matching, graph, projection and elimination examples passed.")
    print(oscillatory_checks(),"interval-bounded phase rectangles and 3 Fourier grids passed.")
    exponents()
    allowance_ledger()
    print(universal_comparisons(),"dimension-uniform monomial comparisons passed.")
    print("Scale, loss, selection and Fourier exponent checks passed.")
    print("PASS. Finite checks only. Analytic claims require the proof.")


if __name__=='__main__':
    main()

