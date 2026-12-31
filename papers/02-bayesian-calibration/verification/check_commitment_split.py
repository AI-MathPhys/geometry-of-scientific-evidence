"""Exact witness checks for the finite model. Python standard library only."""
from fractions import Fraction as F
from itertools import product

def check_noisy():
    e=F(1,20)
    labels=range(3)
    channels=((1-e,e,0),(e,1-e,0),(0,0,1))
    pairs=((0,1,1),(1,0,1),(1-e,1-e,0))
    count=0
    for q in product(range(2),repeat=3):
        for decoder in product(labels,repeat=2):
            success=tuple(sum(channels[i][h] for h in labels if decoder[q[h]]==i) for i in labels)
            split=q[0]!=q[1]
            assert any(all(a<=b for a,b in zip(success,pair)) for pair in pairs[:2+int(split)])
            assert success[1]+success[2]<=2-e*split
            count+=1
    assert count==72
    for (u,v,w),d in [((F(17,30),F(19,90),F(2,9)),F(2,9)),
                      ((F(53,75),F(61,225),F(1,45)),F(49,180))]:
        assert u+v+w==1
        assert max(F(5,13)*(u+w*e),v+w*e,w)==d
        assert F(18,5)*d+F(9,10)*w==1
    j=F(1,5)
    r=F(180,899)
    assert 1-r+r*(2-w*e)==F(6,5)
    assert F(2,5)+r*(1-w*e)==1-r-F(2,5)+r==F(3,5)
    assert F(8,13)>F(3,5)
    assert u+v>=j
    assert r/j==F(900,899)
    delta=F(7,9)-F(3,5)
    assert r/j<=delta/(delta-(1-j)*e)==F(40,31)
    print('72 deterministic plans, J=1/5, R=180/899, R_T=1/5')

def check_family(n,p,eta):
    half=F(1,2)
    d=F(1,n)
    x=half-(p-d)/4
    y=half+d
    j=(p-d)/(1+p+d)
    def free(z):
        assert 0<=z<=1
        return ((1-p)/2+p*z,half+d/2-p*z)
    z=(p-j/(1-j))/(2*p)
    a,b=free(z)
    assert (1-j)*a+j==(1-j)*b+j*y==half
    assert a+b==2*x
    a,b=free((x-eta-(1-p)/2)/p)
    assert (a,b)==(x-eta,x+eta)
    s=(half-b)/(y-b)
    assert (1-s)*a+s>=half and (1-s)*b+s*y==half
    if n==4:
        assert (j,s,s/j)==(F(1,7),F(3,19),F(21,19))
    else:
        assert s==half
        assert s/j>=min(n+2,1/eta if eta else n+2)/24
        if eta==d/4:
            e=eta
            assert (1-4*j/3)*free(z)[0]+4*j/3*(1-e)>=half
            assert (1-4*j/3)*free(z)[1]+4*j/3*(y-e)>=half
            assert (d-e)/(d-e-e)==F(3,2)

if __name__=='__main__':
    check_noisy()
    check_family(4,F(1,2),F(1,64))
    for n in range(16,257):
        for eta in [F(0),F(1,4*n),F(1,32),F(1,1000)]:
            check_family(n,F(5,n)+4*eta,eta)
    print('Six-label example and 964 family cases passed')
