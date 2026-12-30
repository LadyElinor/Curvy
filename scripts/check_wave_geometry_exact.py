"""Dependency-free exact controls for the six-direction geometry and coins."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O to keep assertions enabled")

AXIAL=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
SCALED=((2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1))
SQUARE=((1,0),(0,1),(-1,0),(0,-1))

def hex_collision(s,positive):
    i={9:18,18:36,36:9,54:45,45:27,27:54,21:42,42:21}
    if not positive:
        i={v:k for k,v in i.items()}
    return i.get(s,s)

def moments(s):
    v=[(s>>i)&1 for i in range(6)]
    return (sum(v),sum(a*x for a,(x,y) in zip(v,AXIAL)),sum(a*y for a,(x,y) in zip(v,AXIAL)))

def matmul(a,b):
    return tuple(tuple(sum(x*y for x,y in zip(r,c)) for c in zip(*b)) for r in a)

def main():
    for positive in (False,True):
        for s in range(64):
            z=hex_collision(s,positive)
            assert moments(s)==moments(z)
            assert hex_collision(z,not positive)==s
    for x,y in product(range(-5,6),repeat=2):
        t=[a*x+b*y for a,b in SCALED]
        assert sum(z*z for z in t)==4*(3*x*x+y*y)
        assert sum(z**4 for z in t)==4*(3*x*x+y*y)**2
        assert sum((a*x+b*y)**4 for a,b in SQUARE)==2*(x**4+y**4)
    # Exact projection with scaled coordinates; physical dot uses y*y*3 and /4.
    for directions,scaling in [(SQUARE,1),(SCALED,4)]:
        n=len(directions)
        p=tuple(tuple(F(1,n)+F(2*(a*c+(3 if n==6 else 1)*b*d),n*scaling)
                      for c,d in directions) for a,b in directions)
        eye=tuple(tuple(F(i==j) for j in range(n)) for i in range(n))
        q=tuple(tuple(eye[i][j]-p[i][j] for j in range(n)) for i in range(n))
        assert matmul(p,p)==p and matmul(q,q)==q
        assert matmul(p,q)==tuple((F(0),)*n for _ in range(n))
        assert tuple(zip(*p))==p
        for a in (F(0),F(1,2),F(-1),F(1)):
            c=tuple(tuple(p[i][j]+a*q[i][j] for j in range(n)) for i in range(n))
            gram=matmul(c,c)
            assert gram==tuple(tuple(p[i][j]+a*a*q[i][j] for j in range(n)) for i in range(n))
    print("PASS: 128 Boolean chirality states, 121 isotropy inputs, exact projection and reflection controls")

if __name__=="__main__":
    main()
