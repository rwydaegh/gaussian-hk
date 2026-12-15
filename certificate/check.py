"""Exact arithmetic for the finite Gaussian interference channel example."""

from dataclasses import dataclass
from fractions import Fraction as R
from functools import cache
from math import factorial, isqrt, lcm
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled (omit -O and -OO)")

rows = Path(__file__).with_name("data.txt").read_text(encoding="ascii").splitlines()
data = {name: R(value) for name, value in map(str.split, rows)}
assert len(data) == len(rows) == 17
P, Q = data["P"], data["Q"]
assert (P, Q) == (512000, 6400)
G = R("6.580770374163840351")


def down(x, places):
    """Show a nonnegative rational rounded down, using integer arithmetic."""
    assert x >= 0
    unit = 10**places
    whole, part = divmod(x * unit // 1, unit)
    return f"{whole}.{part:0{places}d}"


@dataclass(frozen=True)
class Bounds:
    lo: R
    hi: R

    def __post_init__(self):
        assert isinstance(self.lo, R) and isinstance(self.hi, R)
        assert self.lo <= self.hi

    def __add__(self, other):
        return Bounds(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Bounds(self.lo - other.hi, self.hi - other.lo)

    def __rmul__(self, c):
        if c < 0:
            return Bounds(c * self.hi, c * self.lo)
        return Bounds(c * self.lo, c * self.hi)


@cache
def logint(n):
    # Enclose n^(1/2^steps) on a dyadic grid by integer square roots.
    assert isinstance(n, int) and n > 0
    if n == 1:
        return Bounds(R(0), R(0))
    scale = 1 << 220
    lo = hi = n * scale
    steps = 0
    while 16 * hi > 17 * scale:
        lo = isqrt(lo * scale)
        hi = isqrt(hi * scale) + 1
        steps += 1

    def series(v, order):
        x = R(v - scale, scale)
        assert 0 <= x <= R(1, 16)
        # Alternating log(1+x) expansion. Even orders bound it from below.
        t = 0
        for k in range(order, 0, -1):
            t = x * (R(1, k) - t)
        return (1 << steps) * t

    return Bounds(series(lo, 40), series(hi, 41))


def ln(x):
    return logint(x.numerator) - logint(x.denominator)


def gaussian_upper():
    p0, q0, beta, eta = (data[key] for key in ("p0", "q0", "beta", "eta"))
    k = 6482
    assert min(p0, q0) > 0 and 0 < 2 * eta < beta < 1
    assert eta * (k - 2) <= 2 * beta

    A0, N0 = 1 + p0 + q0 / 2, 1 + q0 + p0 / 2
    pp = (1 + eta) / A0 + beta / (2 * N0) + beta / ((p0 + 1) * (p0 + 2))
    pq = (1 + eta) / (2 * A0) + beta / N0
    assert min(pp, pq) > 0
    target = 2 * (1 + beta + eta) * G - pp * P - pq * Q

    # Every log in these intercepts has positive weight.
    base = (1 + eta) * ln(A0).hi + beta * (ln(N0).hi + ln(2 * (1 + p0) / (2 + p0)).hi)
    nt = 101 * N0 / 100
    assert (beta + eta) / nt <= beta / N0
    # ln(1.01 N0) <= ln(N0) + 1/100.
    mixed = (
        (1 + eta) * (ln(A0).hi + 1 / A0 - 1)
        + (beta + eta) * (ln(N0).hi + R(1, 100) + 1 / nt - 1)
        + R(1, 2)
    )
    bounds = {"base": base - pp * p0 - pq * q0, "mixed": mixed}

    for name, a, b, px, py, xr, ys, V, M, limits in (
        ("E", R(1), beta, pq, pp, "f", "e", 241000000000, 360000, (311959, 31459, R("1.99"))),
        ("R", beta, R(1), pp, pq, "l", "m", 500000000000, 700000, (3358086746, 532223, 2)),
    ):
        r, s = data[xr] + R(1, 10**27), data[ys] + R(1, 10**27)
        assert r > k > 2 and s > 0
        J, L = 1 + s + r / 2, 1 + r + s / 2
        c, d = 2 * J / 3, 4 * L / 3
        assert c * c / a + d * d / b <= V and max(c / a, d / b) <= M

        # Coefficients in x-k of
        # (x-2)(r+2x) [1 - 2 K(x) (V + M(x+r-2k))].
        A, B = 4 * b / (r * (r - 2)), 3 * eta / r
        S = V + M * (r - k)
        d0, d1 = A * (r + 2 * k) - B * (k - 2), 2 * A - B
        coeffs = (
            (k - 2) * (r + 2 * k) - d0 * S,
            r + 2 * k + 2 * (k - 2) - d1 * S - d0 * M,
            2 - d1 * M,
        )
        assert all(x > limit for x, limit in zip(coeffs, limits, strict=True))
        print(name, "quadratic coefficients >=", *(down(x, 6) for x in coeffs))

        dh = eta / r - 2 * b / (r * (r - 2))
        tx = a / (2 * J) + b / L + dh
        ty = a / J + b / (2 * L) + eta / (s + 2)
        assert dh >= 0 and tx <= px and ty <= py
        print(name, "slope margins >=", down(px - tx, 42), down(py - ty, 42))
        level = a * ln(J).hi + b * ln(L).hi + eta * ln(1 + s / 2).hi
        H = b * ln(2 * b * r / ((b + eta) * (r - 2))).hi + eta * ln(eta * r / (b + eta)).hi
        bounds[name] = level + H - tx * r - ty * s
        if name == "R":
            # The private part has a nonpositive h-slope at h=0 for x <= k.
            assert eta * (k - 2) <= 2 * b and tx - dh <= px
            bounds["R-small"] = level + (b + eta) * ln(2).hi - (tx - dh) * r - ty * s

    for name, bound in bounds.items():
        assert target - bound > R("1.8e-18")
        print(name, "intercept slack >=", down(target - bound, 24))


def density_floor(b):
    if b >= 0:
        # He4 = (x^2-3)^2 - 6.
        return 1 - 6 * b
    # Subtract b²(t²-14t-424)² from 1+b He4+b² He8, for t=x².
    a2 = b + 862 * b**2
    a1 = -6 * b - (420 + 28 * 424) * b**2
    a0 = 1 + 3 * b + (105 - 424**2) * b**2
    assert a2 > 0
    lower = a0 - a1**2 / (4 * a2)
    assert lower > R("0.4349")
    return lower


def mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def hermite(j, i):
    # Coefficient of x^(2i) in probabilists' He_(2j).
    den = (-2) ** (j - i) * factorial(j - i) * factorial(2 * i)
    assert factorial(2 * j) % den == 0
    return factorial(2 * j) // den


@cache
def entropy(terms):
    # Twice entropy minus log(2*pi*e). Each tuple is (received variance, b).
    var = 1 + sum(p for p, _ in terms)
    if all(b == 0 for _, b in terms):
        return ln(var)

    floor = R(1)
    char = [R(1)]
    for p, b in terms:
        assert p > 0
        floor *= density_floor(b)
        g = b * (p / var) ** 2
        char = mul(char, [1, g, g**2] if b < 0 else [1, g])
    # The output density ratio is a conditional expectation of the product
    # of input density ratios under the corresponding Gaussian law.
    assert R(2, 5) < floor <= 1
    char[0] -= 1
    # Convert the perturbation to monomials in x² before taking powers.
    poly = [R(0)] * (2 * len(char) - 1)
    for k, c in enumerate(char):
        for i in range(2 * k + 1):
            poly[i] += c * hermite(2 * k, i)
    den = lcm(*(c.denominator for c in poly))
    poly = [c.numerator * (den // c.denominator) for c in poly]
    power = [1]
    moments = []
    for k in range(1, 9):
        power = mul(power, poly)
        # Standard normal E[X^(2j)] = (2j-1)!!, evaluated by Horner.
        avg = 0
        for j in reversed(range(len(power))):
            avg = power[j] + (2 * j + 1) * avg
        moments.append(R(avg, den**k))
    assert moments[0] == 0 and moments[7] > 0
    # The order-seven remainder uses the integral of (1-s)s^6, equal to 1/56.
    low = sum(2 * (-1) ** k * moments[k - 1] / (k * (k - 1)) for k in range(2, 8))
    high = low + moments[7] / (28 * floor)
    return ln(var) - Bounds(low, high)


def receiver(own, other):
    # Layer order is (common, private). Subtract decoded layers one by one.
    oc, op = own
    tc, tp = [(p / 2, b) for p, b in other]
    levels = (oc, tc, op, tp)
    h = [entropy(tuple(t for t in levels[i:] if t[0])) for i in range(4)]
    return [h[i] - h[i + 1] for i in range(3)]


def schedule():
    e, f, u, p_r, m, v, z, y, a, m1, m2 = (data[k] for k in "e f u l m v z y a m1 m2".split())
    w = 1 - y - z
    assert min(y, z, w) > 0 and w + z + y == 1
    assert all((mass * 10**40).denominator == 1 for mass in (w, z, y))
    assert a > 0 and m1 > 0 and a * m2 == R("-0.00138")
    p, q = (P - z * e - y * p_r) / w, (Q - z * f - y * m) / w
    assert min(p, q, e - u, u, f, p_r, m - v, v) > 0
    silent = (R(0), R(0))
    # B, E, R. Each sender lists its common layer before its private layer.
    states = (
        (w, (silent, (p, 0)), ((q, 0), silent)),
        (z, ((e - u, a * m1), (u, a)), ((f, a * m2), silent)),
        (y, ((p_r, 0), silent), ((m - v, 0), (v, 0))),
    )
    for k, limit in enumerate((P, Q), start=1):
        assert sum(t[0] * sum(var for var, b in t[k]) for t in states) == limit
        for t in states:
            for var, b in t[k]:
                assert var >= 0 and density_floor(b) > R(2, 5)
    return states


def decoding_bounds(states):
    zero = Bounds(R(0), R(0))
    increments = [[zero] * 3 for _ in range(2)]
    for mass, user1, user2 in states:
        for i, pair in enumerate(((user1, user2), (user2, user1))):
            for j, rate in enumerate(receiver(*pair)):
                increments[i][j] += (mass / 2) * rate

    return increments


def compare_layers(states, perturbed):
    """Compare the two input laws for the same schedule and decoding order."""
    def normal(layers):
        return tuple((power, 0) for power, _ in layers)

    baseline = decoding_bounds([(m, normal(s), normal(t)) for m, s, t in states])
    # Step 2 at the other receiver limits each common rate under both laws.
    for rows in (baseline, perturbed):
        for i in (0, 1):
            assert rows[1-i][1].hi < rows[i][0].lo

    unit = R(1, 10**12)
    for i, j, lower in ((1, 1, 1172), (0, 1, 1046), (0, 2, -1173)):
        change = perturbed[i][j] - baseline[i][j]
        assert lower * unit < change.lo <= change.hi < (lower + 1) * unit
    # In each state either V2 is silent (zero increment) or both inputs
    # already have Gaussian laws. Thus the V2 bound is exactly unchanged.
    for _, s, t in states:
        assert t[1][0] == 0 or all(b == 0 for power, b in s + t)
    print("Fixed schedule and order, changes in layer bounds in units of 10^-12")
    print("C1 in (1172,1173), C2 in (1046,1047), V1 in (-1173,-1172), V2 unchanged")


def achievable_sum():
    states = schedule()
    increments = decoding_bounds(states)
    compare_layers(states, increments)
    c1, c2 = R("0.036404127435019128"), R("0.012260636876075930")
    v1, v2 = R("6.478180794313362498"), R("0.053924815539387716")
    rates = ((c1, c2, v1), (c2, c1, v2))
    # Rows are receivers. Columns are own common, other common, own private.
    margins = ((212165, 292, 811), (211785, 822, 814))
    idle, tau = R("1e-20"), R("1e-19")
    assert idle * min(P, Q) > tau
    for i, row in enumerate(increments):
        print(f"Receiver {i + 1} lower bounds (own common, other common, own private)")
        for j, interval in enumerate(row):
            rate = rates[i][j]
            endpoint = rate + R(margins[i][j], 10**21)
            assert endpoint <= interval.lo < endpoint + R(1, 10**21)
            assert 0 < rate < endpoint < 7
            assert endpoint - rate >= R("292e-21")
            assert (1 - idle) * endpoint > rate + 2 * tau
            print(" ", down(endpoint, 21), "=", down(rate, 18), "+", margins[i][j], "* 10^-21")

    assert c1 + v1 == R("6.514584921748381626")
    assert c2 + v2 == R("0.066185452415463646")
    return c1 + v1 + c2 + v2


if __name__ == "__main__":
    gaussian_upper()
    total = achievable_sum()
    assert total == R("6.580770374163845272")
    assert total - G == R(4921, 10**18)
    print("Gaussian sum ceiling ", down(G, 18))
    print("Achievable sum       ", down(total, 18))
    print("Certified gap at least", down(total - G, 18), "nats per use")
    print("All arithmetic checks passed.")
