#!/usr/bin/env python3
"""Independent finite checks. No third-party modules. Run from the project root."""
from collections import Counter
from argparse import ArgumentParser
from pathlib import Path

# Numeric reference data only. James Baker, OEIS A403066, rev. 5.
# https://oeis.org/A403066 (2026-12-13). No reference term drives the search.
REFERENCE = [
    1, 4, 12, 24, 42, 64, 92, 127, 168, 213,
    264, 319, 380, 445, 516, 591, 672, 757, 848, 946,
    1050, 1158, 1272, 1390, 1514, 1642, 1776, 1914, 2058, 2206,
    2360, 2521, 2688, 2859, 3036, 3217, 3404, 3595, 3792, 3993,
    4200, 4411, 4628, 4852, 5082, 5316, 5556, 5800, 6050, 6304,
    6564,
]
WORD = 'ABCACB'


def reference_4h():
    """Read independently published values. The audit runs without network access."""
    rows = [tuple(map(int, line.split()))
            for line in (Path(__file__).parent / 'data' / 'A403005.txt').read_text().splitlines()
            if line.strip() and not line.startswith('#')]
    ensure(len(rows) == 52 and [n for n, _ in rows] == list(range(52)), '4H fixture indices')
    return [value for _, value in rows]


def ensure(test, detail):
    if not test:
        raise AssertionError(detail)


def count(n):
    """Exact closed form. Integer arithmetic including the n=0 exception."""
    if n < 0:
        raise ValueError('distance must be nonnegative')
    if not n:
        return 1
    w = (0, 1, 2, 3, 2, 1)
    j, odd = divmod(n, 2)
    adjustment = 16 - 3*odd - 2*(w[j % 6]**2 + w[(j+odd) % 6]**2)
    q, rem = divmod(21*n*n + adjustment, 8)
    ensure(rem == 0, ('non-integral', n))
    return q


def crawl(word, root, radius):
    """Explore the infinite, unwrapped graph. Use actual letters and raw sites
    (bilayer, side, X, Y). No algebraic shapes or closed counts enter this BFS.
    """
    turns = {'AB', 'BC', 'CA'}
    starts = [1 if c+word[(i+1) % len(word)] in turns else -1
              for i, c in enumerate(word)]
    ensure(all(ch in 'ABC' and ch != word[i-1] for i, ch in enumerate(word)), word)
    seen = {root}
    layer = {root}
    for i in range(radius + 1):
        yield layer
        if i == radius:
            return
        next_layer = set()
        for k, side, x, y in layer:
            j = k+1 if side else k-1
            d = starts[k % len(word)] if side else -starts[j % len(word)]
            for other in ((k, 1-side, x, y), (j, 1-side, x+d, y+d),
                          (j, 1-side, x-2*d, y+d), (j, 1-side, x+d, y-2*d)):
                if other not in seen:
                    next_layer.add(other)
        seen.update(next_layer)
        layer = next_layer


def sizes(word, root, radius):
    return [len(s) for s in crawl(word, root, radius)]


def rhs(a, n):
    ensure(n >= 14, 'would use negative indices')
    return 2*a[n-1] - a[n-2] + a[n-12] - 2*a[n-13] + a[n-14]


def main(r):
    ensure(r >= 50, 'need at least 50 for a non-vacuous full reference check')
    origin = (0, 0, 0, 0)
    # Calibration: same mechanics, other polytypes, deliberately false substitutions.
    diamond = sizes('ABC', origin, 30)
    ensure(diamond == [1] + [(5*n*n+4-(n%2))//2 for n in range(1,31)], '3C')
    wurtzite = sizes('AB', origin, 14)
    ensure(wurtzite == [1,4,12,25,44,67,96,130,170,214,264,319,380,445,516], '2H')
    # ABAC has cubic A sites and hexagonal B/C sites. Match Baker's B-site root.
    four_word, four_root = 'ABAC', (1, 0, 1, 1)
    k, _, x, y = four_root
    ensure(four_word[k-1] == four_word[(k+1) % len(four_word)], '4H root is not hexagonal')
    ensure(x % 3 == y % 3 == 'ABC'.index(four_word[k]), '4H root coordinates')
    four_reference = reference_4h()
    four = sizes(four_word, four_root, len(four_reference)-1)
    ensure(four == four_reference, ('4H A403005',four))
    four_cubic = sizes(four_word, origin, len(four_reference)-1)
    ensure(four_cubic != four_reference and four_cubic[3] != four_reference[3],
           '4H cubic-site substitution went undetected')
    print('4H hexagonal B site matched all 52 A403005 terms. Cubic A-site substitution rejected.')
    print('3C, 2H and 4H calibration passed. Shell 7:',diamond[7],wurtzite[7],four[7])
    for word, start in [('ABCACB',(1,0,1,1)), ('ABCACB',(2,1,2,2))]:
        alt = sizes(word,start,14)
        ensure(alt != REFERENCE[:15], 'a cubic site went undetected')
    print('Negative controls: both non-hexagonal roots detected.')
    # Parity, complete prefix, shell cross-section, formula, stride and recurrence.
    actual = []
    for n, layer in enumerate(crawl(WORD,origin,r)):
        actual.append(len(layer))
        if n == 7:
            by_h = sorted(Counter(2*k+u for k,u,x,y in layer).items())
            ensure(by_h == list(zip(range(-7,8,2),[18,15,18,21,18,15,12,10])),by_h)
            print('Seventh shell (height, count):',by_h)
        if n <= 20:
            ensure(all((2*k+u-n)%2 == 0 and x%3 == y%3 == 'ABC'.index(WORD[k%6])
                       for k,u,x,y in layer), ('plane check',n))
        ensure(len(layer) == count(n), ('closed form',n,len(layer),count(n)))
    ensure(actual[:51] == REFERENCE,'published data')
    print(f'All 51 published terms matched. BFS 0..{r} matched formula ({sum(actual):,} sites).')
    for start in [(0,1,0,0),(3,0,0,0),(3,1,0,0),(-3,1,6,-9)]:
        ensure(sizes(WORD,start,30) == actual[:31],start)
    print('Alternate hexagonal sites matched through 30, including a translated site.')
    ensure(actual[0] == 1 and actual[1] == 4 and actual[2] == 12, 'base cases')
    ensure((actual[14],rhs(actual,14)) == (516,515),'sharp boundary')
    ensure(actual[15] == rhs(actual,15) == 591,'first index')
    for n in range(1,r-11):
        ensure(actual[n+12] - actual[n] == 63*n + 378,('stride',n))
    for n in range(15,r+1):
        ensure(actual[n] == rhs(actual,n), ('rule', n))
    print(f'Recurrence: n=14 rejected (516 vs 515). All {r-14} indices 15..{r} passed.')
    ensure(count(10**6) == 2625000000000,'large example')
    print('Formula only, no BFS: shell 1,000,000 =',f'{count(10**6):,}')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--radius',type=int,default=100)
    main(parser.parse_args().radius)
