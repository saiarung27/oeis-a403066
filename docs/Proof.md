# Coordination shells in the 6H diamond-type net

**An independent proof of the recurrence in OEIS A403066**

Research note · December 13, 2026 · Revised December 14, 2026 · Public note for review

## 1. Result and graph

James Baker's [OEIS A403066](https://oeis.org/A403066) counts distinct atoms at shortest bond distance $n$ from a hexagonal site in the infinite ABCACB tetrahedral net. We use the graph specified by its program, with $n=0$ at the starting atom. The offset is 0,2. The second number in the offset does not shift $n$.

**Theorem.** For any such site, $a(0)=1$. For $n\ge1$ put $L=\lfloor n/2\rfloor$, $R=\lceil n/2\rceil$ and let $w(k)$ repeat $0,1,2,3,2,1$ from $k=0$ in both directions. Then

$$
8a(n)=21n^2+16-3(R-L)^2-2\big(w(L)^2+w(R)^2\big).
$$

In particular $a(n+12)-a(n)=63n+378$ for every $n\ge1$. The empirical rule

$$
a(n)=2a(n-1)-a(n-2)+a(n-12)-2a(n-13)+a(n-14)
$$

holds for all $n\ge15$ and fails at $14$, its first meaningful index.

**Coordinates.** Write $h=2k+u$ for bilayer $k\in\mathbb Z$ and side $u=0,1$ (lower, upper). Set $S(h)=w(\lfloor h/2\rfloor)$. Residues of $w$ modulo 3 are the letters A, B, C, A, C, B coded as 0, 1, 2, 0, 2, 1. Each site in plane $h$ has integer coordinates $X,Y$ both congruent to $S(h)$ modulo 3. Adjacent planes have $g=h\pm1$. With $d=S(g)-S(h)$ the allowed displacements in $(X,Y)$ are

$$
d(1,1),\qquad d(-2,1),\qquad d(1,-2).
$$

Within a bilayer $d=0$, giving one vertical bond. Between bilayers $d=\pm1$, giving three bonds. The sign follows the cyclic order of letters and reverses on traversing a bond backwards. These are exactly the directions of the OEIS program. We take the origin $(h,X,Y)=(0,0,0)$ first.

Change coordinates by $X=S(h)-3x$, $Y=S(h)-3y$. This gives a bijection with $(x,y)\in\mathbb Z^2$ in each plane. A step now adds $(0,0)$, $(d,0)$ or $(0,d)$ to $(x,y)$. For example, a raw displacement $(-2d,d)$ gives $3(x'-x)=d-(-2d)=3d$ and $3(y'-y)=d-d=0$. Since each raw displacement is coordinatewise congruent to $(d,d)$ modulo 3, a walk cannot leave the prescribed residue classes. Multiple paths to a point will count only once.

## 2. Which points can be reached?

Let $D(h)=|\lceil h/2\rceil|$. For a walk of exactly $n$ steps the possible heights satisfy $|h|\le n$ and $h\equiv n\pmod 2$. At each such height set

$$
r=n-D(h),\qquad A=(r+S(h))/2,\qquad B=(r-S(h))/2.
$$

**Lemma.** The exact-length endpoints in this plane are precisely the integer points of

$$
P(A,B)=\{(x,y): -B\le x,y,x+y\le A\},
$$

where all three expressions obey both bounds. Here $A,B$ are nonnegative integers.

**Proof.** A monotone trip from 0 to $h$ crosses $D(h)$ vertical bonds and $|\lfloor h/2\rfloor|$ slanted bonds. Indeed, upwards the first bond is vertical, downwards the first is slanted, and the two types alternate. Slanted signs telescope to $S(h)$. At $n=|h|$ the two allowances are exactly the numbers of positive and negative slanted signs. For each two extra steps both allowances increase by one. This proves integrality and nonnegativity.

Consider a final step from plane $g$ at time $n-1$ to plane $h$ at time $n$. Across a vertical bond $S$ stays fixed and $D$ changes by one. Both allowances either stay fixed or go up by one, and neither planar coordinate changes. Across a slanted bond $D$ is fixed. Sign $+1$ increases just $A$ by one, while sign $-1$ increases just $B$ by one. Under any allowed move each of $x,y,x+y$ stays put or changes by that sign. This proves containment by induction from $P(0,0)=\{(0,0)\}$.

For the converse we use the union of $P(a,b)$ and its translates by $(1,0)$ and $(0,1)$. This union is exactly $P(a+1,b)$ for $a,b\ge0$. Indeed, if $x=a+1$, necessarily $-b\le y\le0$, so subtracting one from $x$ works. The case $y=a+1$ is symmetric. If neither exceeds $a$, the only possible new points have $x+y=a+1$. Then both coordinates are positive and subtracting 1 from $x$ works. Negating both coordinates gives the corresponding union for $P(a,b+1)$.

For $n>0$ choose $g=h-1$ when $h\ge0$, and $g=h+1$ otherwise. This is admissible at time $n-1$, even at $h=0$ since then $n\ge2$. We have $D(g)\le D(h)$. Thus a vertical step preserves both allowances, and the slanted cases give precisely the two unions just proved. Every point has a predecessor. In the central plane we use $g=-1$, for which $D(-1)=D(0)=0$ and $S(0)-S(-1)=-1$. Induction completes the proof.

## 3. From endpoints to shortest distances

Write $T(A,B)$ for the number of lattice points in $P(A,B)$. In row $x$, from $-B$ through $A$, the coordinate $y$ runs from $\max(-B,-B-x)$ to $\min(A,A-x)$. The row contains $A+B+1-|x|$ points. Hence, with $r=A+B$,

$$
T(A,B)=(r+1)^2-\frac{A(A+1)+B(B+1)}2,
$$

$$
4T(A,B)=3r^2+6r+4-(A-B)^2.
$$

The two extreme planes $h=\pm n$ contain only new points for $n\ge1$. At every other admissible height, all earlier visits already occur among the endpoints at time $n-2$. This follows from parity and the option to traverse a bond and immediately return. Subtracting those endpoints removes exactly the old points. Both allowances at time $n-2$ are nonnegative, so the new count there is

$$
T(A,B)-T(A-1,B-1)=3r.
$$

**Sum over planes.** Put $p=n\bmod 2$. Write $h=2i-p$ with $-L\le i\le R$. These heights are distinct and exhaust all possibilities. Now $D(h)=|i|$. On the bottom plane $r=R$ and $S(-n)=w(-R)=w(R)$. On the top plane $r=L$ and $S(n)=w(L)$. With $C(t)=3t^2+6t+4-w(t)^2$, this yields

$$
4a(n)=C(R)+C(L)+12\sum_{i=-L+1}^{R-1}(n-|i|).
$$

There are $n-1$ interior planes. The sum of their absolute indices is $[L(L-1)+R(R-1)]/2$, including the empty case at $n=1$. Substitution and $L+R=n$ give

$$
4a(n)=12n^2-3(L^2+R^2)+8-w(L)^2-w(R)^2.
$$

Using $2(L^2+R^2)=n^2+(R-L)^2$ gives the stated closed formula. At $n=0$ the two ends coincide. Counting the starting point once gives $a(0)=1$.

**Example.** For $n=7$, the heights are $-7,-5,-3,-1,1,3,5,7$. The end planes contribute $T(3,1)=18$ and $T(3,0)=10$. The six interior counts are $3$ times $5,6,7,6,5,4$, respectively. Thus $a(7)=18+99+10=127$. In particular the plane $h=-1$ contributes $T(4,3)-T(3,2)=48-27=21$.

## 4. Period, boundary and all hexagonal sites

Increasing $n$ by 12 adds 6 to both $L$ and $R$. Thus all terms except the quadratic term repeat in the formula for $8a(n)$. For $n\ge1$,

$$
a(n+12)-a(n)=21\big((n+12)^2-n^2\big)/8=63n+378.
$$

Write $J(k)=a(k+12)-a(k)$. The displayed linear function has zero second difference. For $n\ge15$, all three arguments below are positive, so

$$
0=J(n-12)-2J(n-13)+J(n-14).
$$

Expanding and isolating $a(n)$ gives the recurrence in Section 1. At $n=14$ the formula gives $a(14)=516$, but the proposed right side is $2(445)-380+12-2(4)+1=515$. At $n=15$ both sides are 591.

**Changing the starting atom.** A bilayer is hexagonal when the letters on its two sides agree. In ABCACB these are exactly the bilayers $k_0$ divisible by 3. For a root $(h_0,X_0,Y_0)$ with $h_0=2k_0+u_0$, define $\sigma=1$ when $k_0$ is divisible by 6 and $\sigma=-1$ otherwise. The bijection

$$
(h,X,Y)\longmapsto(h_0+(-1)^{u_0}h,\ X_0+\sigma X,\ Y_0+\sigma Y)
$$

maps the origin to this root. The new bilayer number is $k_0+(-1)^{u_0}\lfloor h/2\rfloor$. Since $w(-k)=w(k)$ and $w(k+3)=3-w(k)$, the lifted letter becomes $S(h)$ or $3-S(h)$, respectively for $\sigma=1$ or $-1$. Thus every difference $d$ is multiplied by $\sigma$, precisely as are the planar displacements. The residues are preserved in the new planes because $X_0,Y_0$ are multiples of 3. The map and its inverse preserve bonds, so all these roots have the same shortest-distance counts. This completes the proof.

**Established theory.** Nakamura, Sakamoto, Mase and Nakagawa, [*Coordination sequences of crystals are of quasi-polynomial type*](https://doi.org/10.1107/S2053273320016769), Acta Crystallographica A **77** (2021), 138–148, Theorems 1.1 and 2.2, prove eventual quasi-polynomial behavior and rational generating functions for periodic crystal graphs. Our calculation gives the explicit formula, the twelve-step increment and its exact validity range for this particular graph. We make no claim that the existence of an eventual recurrence is new.

**Provenance and scope.** James Baker, [OEIS A403066, revision 5](https://oeis.org/history?seq=A403066), is the source of the graph and empirical recurrence. A related geometric counting technique appears in [Conway and Sloane, section 4](https://neilsloane.com/doc/Me220.pdf#page=19) for Barlow contact graphs. The argument above is self-contained. This AI-assisted note includes a Lean 4 verification in `Crystal.A403066`. No priority claim is made. The full [1991 O’Keeffe paper](https://doi.org/10.1021/cm00014a025) was unavailable for comparison. This result concerns the infinite ideal graph, without physical surfaces, defects or material-property predictions.
