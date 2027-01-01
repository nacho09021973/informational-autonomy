"""Controles finitos independientes de CertReversible.lean. Solo Python estándar."""
from collections import Counter
from fractions import Fraction
from itertools import product


def prepared_pair():
    """Example con fase (v-u) mod n. Al inicio u=v, ambos marginales uniformes."""
    starts = states = 0
    for h in [*range(1, 21), 30, 62, 126]:
        n = h + 2
        initial = [(b, u, u) for b in range(2) for u in range(n)]
        for col in range(3):
            assert len(set(Counter(z[col] for z in initial).values())) == 1
        for law in range(2):
            def move(z):
                b, u, v = z
                j = (v - u) % n
                if b == law:
                    j = {0: n - 1, n - 1: 0}.get(j, j)
                elif j <= h:
                    j = (j + 1) % (h + 1)
                return b, u, (u + j) % n

            images = {move(z) for z in product(range(2), range(n), range(n))}
            assert len(images) == n * len(initial) == 2 * n * n
            states += len(images)
            for start in initial:
                starts += 1
                b, u, v = start
                orbit = []
                while True:
                    j = (v - u) % n
                    orbit.append((b if j in (0, n - 1) else 1 - b, j in (1, n - 1)))
                    b, u, v = move((b, u, v))
                    if (b, u, v) == start:
                        break
                assert not orbit[0][1] and orbit[1][1]
                for t, (_, on) in enumerate(orbit):
                    if on:
                        assert all(orbit[(t + k) % len(orbit)][0] == law for k in range(h))
    assert (states, starts) == (101176, 1896)
    print("Example · estados por ley acumulados, arranques", states, starts)


def waiting():
    """Wait.Ring. Cada ley recorre un ciclo y deja fijo el extremo opuesto."""
    cases = starts = 0
    for m in [*range(1, 33), 198, 2046]:
        horizons = range(1, (m + 2) // 2 + 1) if m <= 32 else [(m + 2) // 2]
        for h in horizons:
            cases += 1
            for law in range(2):
                orbit = list(range(m + 1)) if law == 0 else list(range(m + 1, 0, -1))
                # El único aviso del ciclo está al comienzo.
                assert all((x in (0, m + 1)) == (t == 0) for t, x in enumerate(orbit))
                assert all((x >= h) == law for x in orbit[:h])
                delays = {x: m + 1 - t for t, x in enumerate(orbit) if t > 0}
                assert set(delays) == set(range(1, m + 1))
                assert all(d == (x if law else m + 1 - x) for x, d in delays.items())
                assert max(delays.values()) == m
                starts += m
    assert (cases, starts) == (290, 16728)
    print("Wait.Ring · casos, arranques", cases, starts)


def shift(a, b, law):
    """Una vuelta completa. Se guarda la traza solo para el auditor."""
    x, y = a, b
    for _ in range(len(a)):
        yield x, y
        if law == 0:
            x = x[1:] + x[:1]
        else:
            y = y[1:] + y[:1]
    assert (x, y) == (a, b)


def blocks():
    total = accepted = pulses = 0
    for h, k in [(2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (4, 1), (5, 1)]:
        length = (k + 1) * h
        total += 4 ** length
        count = last = 0
        local = set()
        for a, b in product(product(range(2), repeat=length), repeat=2):
            if len(set(a[:h])) < 2 or len(set(b[:h])) < 2:
                continue
            if not any(a[j:j+h] == (b[0],) * h for j in range(h, length, h)):
                continue
            if not any(b[j:j+h] == (1-a[0],) * h for j in range(h, length, h)):
                continue
            count += 1
            local.add((a[0], b[0]))
            for law in range(2):
                trace, events = [], []
                for t, (x, y) in enumerate(shift(a, b, law)):
                    trace.append((x[0], y[0]))
                    if x[:h] == (y[0],) * h or y[:h] == (1-x[0],) * h:
                        events.append(t)
                assert events and 0 < events[0] <= k * h
                pulses += len(events)
                for t in events:
                    for j in range(h):
                        u, v = trace[(t+j) % length]
                        assert u ^ v == law
                first = next(t for t, z in enumerate(trace) if z != trace[0])
                assert first < h and trace[first][1-law] == trace[0][1-law]
                last = max(last, first)
        assert last == h - 1 and len(local) == 4
        p = Fraction(1, 2 ** h)
        assert Fraction(count, 4 ** length) == ((1 - 2*p) * (1 - (1-p)**k))**2
        accepted += count
    assert (total, accepted, pulses) == (1450240, 14908, 77480)
    print("Shift.Blocks · configuraciones, admisibles, avisos", total, accepted, pulses)


def history():
    """Error de Bayes exacto, con leyes equiprobables y sin preparación."""
    length = 8
    now = [[Counter(), Counter()] for _ in range(length)]
    past = [[Counter(), Counter()] for _ in range(length)]
    for a, b in product(product(range(2), repeat=length), repeat=2):
        for law in range(2):
            prefix = ()
            for t, (x, y) in enumerate(shift(a, b, law)):
                pair = x[0], y[0]
                prefix += (pair,)
                now[t][law][pair] += 1
                past[t][law][prefix] += 1

    def error(left, right):
        return Fraction(sum((left & right).values()), 2 * 4 ** length)

    for t in range(length):
        instant, saved = error(*now[t]), error(*past[t])
        assert instant == Fraction(1, 2) and saved == Fraction(1, 2 ** (t+1))
        print("t, error instantáneo, error con historia", t, instant, saved)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Ejecutar sin -O y con las aserciones habilitadas")
    prepared_pair()
    waiting()
    blocks()
    history()
