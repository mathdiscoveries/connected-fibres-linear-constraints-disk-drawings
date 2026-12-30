"""Check the example, the spirals and the polygons in exact arithmetic."""

# Standard Library
from fractions import Fraction as Q

# First Party
from ouropen_emit import Emitter

# the two drawings of Figure 1: corners, pinned points, other vertices
CORNERS = ((100, 0), (-60, 80), (-60, -80))
PINNED = ((-12, 0), (-17, 3))
SLOW = ((17, -39), (-58, 74), (-57, 44), (4, -22))
FAST = ((38, 29), (-59, -3), (10, 0), (-28, 6))


def area(a, b, c):
    """Twice the signed area of a triangle."""
    return (b[0] - a[0])*(c[1] - a[1]) - (b[1] - a[1])*(c[0] - a[0])


def inside(z, triangle):
    a, b, c = triangle
    return min(area(a, b, z), area(b, c, z), area(c, a, z)) > 0


def split(faces, face, new):
    """Insert a vertex into a face."""
    faces.remove(face)
    a, b, c = face
    faces += [(a, b, new), (b, c, new), (c, a, new)]


def is_drawing(faces, at, boundary):
    """All faces positive, and their areas add up to that of the polygon."""
    m = len(boundary)
    whole = sum(area(boundary[0], boundary[q], boundary[q + 1])
                for q in range(1, m - 1))
    sizes = [area(*(at[v] for v in f)) for f in faces]
    return min(sizes) > 0 and sum(sizes) == whole


def full_turns(points, centre, end):
    """Half the number of side changes of a path around the centre.

    The sides are those of the line from the centre to the point end. The path
    starts and stops on the right of it, and every step turns counterclockwise
    by less than a half turn. Let the path then go on to the point end. If the
    angle is measured from the direction of this point and starts between
    minus a half turn and 0, then it ends at this number of full turns. Only
    signs of determinants are used.
    """
    assert all(area(centre, a, b) > 0 for a, b in zip(points, points[1:]))
    side = [area(centre, end, z) for z in points]
    assert all(side) and side[0] < 0 and side[-1] < 0
    return sum((a > 0) != (b > 0) for a, b in zip(side, side[1:]))//2


def rounded(point, bits):
    return tuple(Q(round(c*2**bits), 2**bits) for c in point)


def next_corner(t, yi, yj, stay):
    """The new vertex of one spiral step, as in Lemma 15 (One step)."""
    p, q, r = t
    side = [area(yj, yi, z) for z in t]
    assert side[1] and side[2]
    if side[1]*side[2] > 0:
        assert not stay
        aim, toward = p, p
    else:
        a, b = (r, p) if side[0]*side[2] < 0 else (p, q)
        sa, sb = area(yj, yi, a), area(yj, yi, b)
        aim = tuple((a[c]*sb - b[c]*sa)/Q(sb - sa) for c in (0, 1))
        toward = r if stay else q
    middle = tuple((yi[c] + yj[c])/Q(2) for c in (0, 1))
    for h in range(10, 2049, 4):
        s = Q(1, 2**h)
        z = rounded([(1 - 2*s)*aim[c] + s*(middle[c] + toward[c])
                     for c in (0, 1)], 2*h + 128)
        new = area(yj, yi, z)
        if (new and (new*side[2] > 0) == stay and inside(z, t)
                and inside(yi, (q, r, z)) and inside(yj, (q, r, z))):
            return z
    raise AssertionError('no step found')


def words(n):
    """The n words of stays (True) and switches (False)."""
    return [[True, False]*(2*(n - 1 - s)) + [False]*(4*s) for s in range(n)]


def spiral_disk(boundary, near, n):
    """Draw one triangulation in n ways; near[0], near[1] have a gap."""
    m, k = len(boundary), len(near)
    centre = [sum(Q(p[c]) for p in boundary)/m for c in (0, 1)]
    pull = lambda p, s: tuple(p[c] + s*(centre[c] - p[c]) for c in (0, 1))
    a, b = pull(boundary[near[0]], Q(1, 50)), near[1]
    at = {('b', q): tuple(map(Q, p)) for q, p in enumerate(boundary)}
    at['a'] = a
    faces = [('a', ('b', q), ('b', (q + 1) % m)) for q in range(m)]
    first = ('a', ('b', b), ('b', (b + 1) % m))
    low = tuple(at[first[1]][c] + (at[first[2]][c] - at[first[1]][c])/40
                for c in (0, 1))
    yi = tuple(a[c] + (low[c] - a[c])/40 for c in (0, 1))
    yj = tuple(low[c] + (a[c] - low[c])/40 for c in (0, 1))
    for l in range(2, k):
        face = next(f for f in faces if f != first and ('b', near[l]) in f)
        others = [at[v] for v in face if v != ('b', near[l])]
        p = at['b', near[l]]
        at['v', l] = tuple(p[c] + sum(o[c] - p[c] for o in others)/60
                           for c in (0, 1))
        split(faces, face, ('v', l))
    steps = 4*(n - 1)
    chain = [*first] + [('z', h) for h in range(3, 3 + steps)]
    for h in range(steps):
        split(faces, tuple(chain[h:h + 3]), chain[h + 3])
    split(faces, tuple(chain[-3:]), ('v', 0))
    split(faces, (*chain[-2:], ('v', 0)), ('v', 1))
    levels = []
    for word in words(n):
        x = dict(at)
        for h, stay in enumerate(word):
            x[chain[h + 3]] = next_corner([x[v] for v in chain[h:h + 3]],
                                          yi, yj, stay)
        x['v', 0], x['v', 1] = yi, yj
        assert is_drawing(faces, x, boundary)
        levels.append(full_turns([x[v] for v in chain[2:]], yj, yi))
    assert len(x) - m == k + steps + 1 <= 16*n + 4 + 4*k + m*(m - 3)//2
    return levels == list(range(n - 1, 2*n - 1))


def example():
    """The two drawings with six interior vertices."""
    faces = [(0, 1, 2)]
    for h in range(4):
        split(faces, (h, h + 1, h + 2), h + 3)
    split(faces, (4, 5, 6), 7)
    split(faces, (5, 6, 7), 8)
    ok, values = True, []
    for chain in (SLOW, FAST):
        at = CORNERS + chain + PINNED
        ok &= is_drawing(faces, at, CORNERS)
        values.append(full_turns(at[2:7], PINNED[1], PINNED[0]))
    return ok, values, len(at) - 3


def faces_of(corners, u):
    """Corners at which the functional u is largest."""
    value = [u[0]*x + u[1]*y for x, y in corners]
    return {c for c, v in zip(corners, value) if v == max(value)}


def main():
    out = Emitter()
    ok, values, inner = example()
    out.check('example', ok and values == [1, 2])
    out.emit('example_vertices', inner,
             note='Interior vertices of the triangulation of Figure 1')
    square = ((0, 0), (1, 0), (1, 1), (0, 1))
    pentagon = ((0, 0), (2, 0), (2, 1), (1, 2), (0, 2))
    marked = ((0, 0), (1, 0), (2, 0), (2, 2), (1, 2), (0, 2))
    out.check('spirals', all(
        spiral_disk(p, near, n)
        for p, near in ((square, (0, 2)), (pentagon, (3, 1, 0)),
                        (marked, (2, 4, 0, 0)), (CORNERS, (1, 0)))
        for n in range(1, 5)))
    u, v = (2, 1), (1, 2)
    minus = lambda w: (-w[0], -w[1])
    out.check('square', bool(faces_of(square, u) & faces_of(square, v))
              and bool(faces_of(square, minus(u)) & faces_of(square, minus(v))))
    out.check('pentagon', not faces_of(pentagon, u) & faces_of(pentagon, v))
    out.check('words', all(
        len(w) == 4*(n - 1) and (not w or not w[-1])
        and w.count(False) == 2*(n - 1 - s) + 4*s
        and not any(a and b for a, b in zip(w, w[1:]))
        for n in range(1, 30) for s, w in enumerate(words(n))))
    out.save()


if __name__ == '__main__':
    main()
