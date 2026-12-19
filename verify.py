"""Independent rational checks and vector figure generation, Python standard library."""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O so all checks execute")
ROOT = Path(__file__).resolve().parent
Z, O = F(0), F(1)


def law(row):
    return min(row) >= 0 and sum(row) == 1


def split(p, w, q):
    assert law(p) and law(w) and all(map(law, q)) and len(w) == len(q)
    joint = [[wi * qi[s] for wi, qi in zip(w, q)] for s in range(len(p))]
    assert list(map(sum, joint)) == list(p)
    K = [[m / ps for m in row] if ps else list(w) for ps, row in zip(p, joint)]
    assert all(map(law, K))
    for i in range(len(w)):
        assert sum(ps * row[i] for ps, row in zip(p, K)) == w[i]
        for s in range(len(p)):
            assert p[s] * K[s][i] == joint[s][i]
    return K


def bases(p, q, v):
    """Enumerate all column-independent supports by exact rectangular elimination."""
    for n in range(1, min(len(q), len(p)) + 1):
        for support in combinations(range(len(q)), n):
            m = [[q[i][s] for i in support] + [ps] for s, ps in enumerate(p)]
            for j in range(n):
                pivot = next((i for i in range(j, len(m)) if m[i][j]), None)
                if pivot is None:
                    break
                m[j], m[pivot] = m[pivot], m[j]
                m[j] = [x / m[j][j] for x in m[j]]
                for i in range(len(m)):
                    if i != j:
                        m[i] = [x - m[i][j]*y for x, y in zip(m[i], m[j])]
            else:
                w = [row[-1] for row in m[:n]]
                if not any(row[-1] for row in m[n:]) and law(w) and min(w)>0:
                    split(p, w, [q[i] for i in support])
                    yield sum(wi*v[i] for wi, i in zip(w, support)), support, w


def binary(p):
    return (1-p, p)


def check_menu():
    # Zero state and unused label, then pure menus with and without a competing atom.
    split((O,Z), (O,Z), [(O,Z),(Z,O)])
    for n in range(1,7):
        q = [tuple(F(i == j) for i in range(n)) for j in range(n)]
        p = (F(1,n),)*n
        if n > 1:
            assert list(bases(p, q + [p], [O]*n+[Z])) == [
                (Z,(n,),[O]), (O,tuple(range(n)),list(p))]
        assert max(bases(p,q,[O]*n))[2] == list(p)
    x = [F(i,10) for i in (0,1,3,4,6,8,10)]
    v = [F(i,10) for i in (1,2,7,4,6,9,5)]
    points = []
    for j in range(101):
        p = F(j,100)
        value, _, _ = max(bases(binary(p),list(map(binary,x)),v))
        assert value == min(F(1,10)+2*p, F(29,50)+F(2,5)*p, F(5,2)-2*p)
        points.append((p,value))
    return list(zip(x,v)), points


def two(p,k,a,b):
    if not a:
        assert not b
        x, y = O, p
    else:
        x, y = b/a, (p-b)/(1-a)
    assert y < k <= x
    split(binary(p), (a,1-a), [binary(x),binary(y)])
    assert a*x == b


def vertices(p,k,t,l,r):
    # Half spaces A*a + B*b <= C from the two-state joint mass table.
    H = [(-O,Z,Z),(O,Z,O),(Z,-O,Z),(Z,O,p),(-O,O,Z),(O,-O,1-p),
         (k,-O,Z),(k,-O,k-p), (l*t,-l,-r)]
    # Rejection requires p-b <= k(1-a), i.e. k*a-b <= k-p.
    for (A,B,C),(D,E,G) in combinations(H,2):
        det = A*E-D*B
        if det:
            a,b = (C*E-G*B)/det,(G*A-C*D)/det
            if all(i*a+j*b <= h for i,j,h in H):
                assert p-b < k*(1-a)
                yield a,b


def check_threshold():
    mesh = [F(i,8) for i in range(9)]
    n = m = s = 0
    probes = set()
    for p,k in product(mesh,mesh[1:]):
        values = [F(x>=k) for x in mesh]
        opt = max(bases(binary(p),list(map(binary,mesh)),values))[0]
        assert opt == min(O,p/k)
        assert p-k*opt == max(Z,p-k)
        if p >= k:
            continue
        for a in mesh:
            for b in mesh:
                if k*a <= b <= min(a,p):
                    two(p,k,a,b)
                    n += 1
        for t,l in product(mesh[1:], (F(1,3),F(3,4),O)):
            top, free = l*(1-t)*p, l*(p-t*p/k)
            for r in sorted({Z,top/2,top,top+F(1,100),max(Z,free)}):
                pts = list(vertices(p,k,t,l,r))
                assert bool(pts) == (r <= top)
                m += 1
                if not pts:
                    continue
                a = min(p/k,(p-r/l)/t)
                assert max(pts) == (a,p)
                two(p,k,a,p)
                assert (a==p/k) == (r<=free)
                for c in (Z,F(1,20)):
                    assert p/k-(l*a-c) == (1-l)*p/k+c+max(Z,(r-free)/t)
            if t > p:
                # Use k as the right edge of a trust bin, with three distinct probes.
                u = k - (1-l)/8
                probes.add((p,t,u))
                cutoff = p+(t-p)/u
                biased = [F(t <= (1-u)*p+u*x) for x in mesh]
                grid = sorted(set(mesh + ([cutoff] if cutoff <= 1 else [])))
                assert biased == [F(cutoff<=x) for x in mesh]
                score = max(bases(binary(p),list(map(binary,grid)),
                                  [F(t <= (1-u)*p+u*x) for x in grid]))[0]
                assert score == (p/cutoff if cutoff<=1 else Z)
                if cutoff <= 1:
                    assert p/t-score == p*(t-p)*(1-u)/(t*(u*p+t-p))
                s += 1
    assert len(probes) == s
    return n,m,s


def dec(x):
    # Round nonnegative plot coordinates only after all comparisons.
    assert x >= 0
    y = round(x*10**6)
    return f"{y//10**6}.{y%10**6:06d}"


def xy(p):
    return '('+','.join(map(dec,p))+')'


def path(points):
    return ' -- '.join(map(xy,points))


def write(name, lines):
    (ROOT/name).write_text('\n'.join(lines)+'\n', encoding='ascii')


def figures(atoms, points):
    lines = [r'\begin{tikzpicture}[x=11cm,y=4.8cm,font=\small]',
             r'\foreach \x in {0,.2,.4,.6,.8,1}{\draw[gridline] (\x,0)--(\x,1);',
             r'\node[below] at (\x,0) {\x};\node[left] at (0,\x) {\x};',
             r'\draw[gridline] (0,\x)--(1,\x);}',
             r'\draw[ink] (0,1)--(0,0)--(1,0);',
             r'\draw[thick,sea] '+path([points[i] for i in (0,30,80,100)])+';',
             r'\draw[dashed,ink] (.4,0)--(.4,.74)--(0,.74);',
             r'\fill[sea] (.4,.74) circle (2.1pt) node[above=4pt] {$V(.4)=.74$};',
             r'\node[below=17pt] at (.5,0) {Probability of the good state};',
             r'\node[rotate=90] at (-.105,.5) {Sender payoff};']
    lines += [r'\fill[clay] '+xy(pt)+' circle (2.5pt);' for pt in atoms]
    write('envelope.tex', lines+[r'\end{tikzpicture}'])
    p,k,t,l,c = F(3,10),F(3,5),F(1,2),F(4,5),F(1,25)
    free, top = l*(p-t*p/k), l*(1-t)*p
    frontier = [(r,l*max(vertices(p,k,t,l,r))[0]-c) for r in (Z,free,top)]
    assert frontier == [(Z,F(9,25)), (F(1,25),F(9,25)), (F(3,25),F(1,5))]
    a,b = max(vertices(p,k,t,l,F(2,25)))
    assert (a,b,l*a-c) == (F(2,5),p,F(7,25))
    assert split(binary(p),(a,1-a),[binary(b/a),binary(Z)]) == [[F(1,7),F(6,7)],[O,Z]]
    corners = sorted(set(vertices(p,k,t,l,Z)))
    assert corners == [(Z,Z),(p,p),(p/k,p)]
    write('region.tex', [r'\begin{tikzpicture}[x=10cm,y=8cm,font=\small]',
        r'\draw[ink] (0,.35) node[above] {$b$} -- (0,0) -- (.58,0) node[right] {$a$};',
        r'\foreach \x in {.1,.2,.3,.4,.5}{\node[below] at (\x,0) {\x};}',
        r'\foreach \y in {.1,.2,.3}{\node[left] at (0,\y) {\y};}',
        r'\draw[sea,thick,fill=sea!13] '+path(corners)+r' -- cycle;',
        r'\draw[clay,dashed] (0,0)--(.56,.28) node[right] {$b=ta$};',
        r'\draw[ink,dotted] (.5,0)--(.5,.30);',
        r'\fill[ink] (.5,.30) circle (2pt);',
        r'\node[above] at (.39,.31) {$b=p$};',
        r'\node[below left] at (0,0) {$0$};',
        r'\end{tikzpicture}'])
    write('frontier.tex',[r'\begin{tikzpicture}[x=38cm,y=7cm,font=\small]',
        r'\draw[ink] (0,.41) node[above] {$G$} -- (0,0) -- (.14,0) node[right] {$r$};',
        r'\foreach \x in {.04,.08,.12}{\node[below] at (\x,0) {\x};}',
        r'\foreach \y in {.2,.36}{\node[left] at (0,\y) {\y};}',
        r'\draw[ink,dotted] (.04,0)--(.04,.36) (.12,0)--(.12,.2)--(0,.2);',
        r'\draw[clay,very thick] '+path(frontier)+';',
        r'\fill[clay] (.04,.36) circle (2pt) node[above] {free floor};',
        r'\fill[clay] (.12,.20) circle (2pt);',
        r'\node[below left] at (0,0) {$0$};',
        r'\end{tikzpicture}'])


if __name__ == "__main__":
    data = check_menu()
    n,m,s = check_threshold()
    figures(*data)
    print("PASS  exact menu LP at 101 priors, pure menus 1..6, null state and unused label")
    print(f"PASS  72 threshold LPs, {n} joint-mass grid witnesses, {s} biased LPs")
    print(f"PASS  {m} robust LPs including infeasible floors, binding constraints and fee identities")
    print("PASS  envelope.tex region.tex frontier.tex")
