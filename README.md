# Counting atoms in a 6H diamond-type network

**Independent proof for review · [OEIS A403066](https://oeis.org/A403066) · Lean 4.38.0-rc2**

**Archived research note.** [Version 1.0.0 on Zenodo](https://doi.org/10.5281/zenodo.25194452), published December 14, 2026 under CC BY 4.0, contains the four-page proof, illustrated guide and the complete source at commit `885dd175dca0520fff5eeb1855d13e4cc3de3258`. It includes AI-assistance disclosure and makes no priority or peer-review claim. [Citation metadata](CITATION.cff) is provided for reuse.

Pick an atom in a hexagonal layer of the ideal ABCACB stack. Count each atom once, according to the fewest bonds needed to reach it. The answer seven bonds away is **127**. The proof below explains the pattern for every distance and why the empirical recurrence starts at 15.

[![Verify proof](https://github.com/saiarung27/oeis-a403066/actions/workflows/verify.yml/badge.svg)](https://github.com/saiarung27/oeis-a403066/actions/workflows/verify.yml)

[Read the hand proof](docs/Proof.md) · [Check the formal statement](Crystal/HexSites.lean) · [Inspect the run log](audit/verified.txt)

## Why the distinction matters

A program that accidentally builds ordinary cubic diamond can pass its first six distance checks. The difference emerges at the seventh.

| Shortest bond distance | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3C diamond | 1 | 4 | 12 | 24 | 42 | 64 | 92 | 124 |
| 6H, hexagonal site | 1 | 4 | 12 | 24 | 42 | 64 | 92 | **127** |

The small counts were already available. An exact formula provides reference values beyond any table. A mismatch can reveal a modeling error. A match alone cannot identify a crystal. These counts concern connectivity in an infinite graph. They do not predict the physical properties of a sample. For background on the use of coordination sequences in crystallography, see [Grosse-Kunstleve, Brunner and Sloane (1996)](https://neilsloane.com/doc/ac96cs/).

## Follow the argument

1. **Count destinations.** A walk out and back takes two steps and ends at home. Home belongs to shell zero. Counting walks would give a different sequence.
2. **Slice by height.** Every step goes up or down one plane. After seven steps the eight possible heights are −7, −5, −3, −1, 1, 3, 5 and 7.
3. **Map each slice.** Give each atom a two-number address. Each slanted step can change at most one address number by one. The stacking letters determine the sign. The proof shows that every address inside the resulting bounds can be reached.
4. **Remove the old atoms.** On the plane at height −1, there are 48 destinations after seven steps. Of these, 27 could also be reached in five. Any earlier walk there can be extended to five by traveling out and back. Exactly 21 are new.
5. **Add the planes.** The eight contributions are 18 + 15 + 18 + 21 + 18 + 15 + 12 + 10 = 127. The same row count works at any positive distance.
6. **Use the repeat.** Twelve more steps advance each half-distance by six bilayers, a full repeat. Only the quadratic term changes. Successive twelve-step jumps increase by 63.
7. **Check the exception.** At zero the two end planes coincide. Home counts once. Using the recurrence at 14 would incorrectly give 515 in place of 516. It works from 15 onward.
8. **Move the starting point.** Translation and reflection preserve bonds between the corresponding sites, so the proof covers either side of every hexagonal bilayer. It does not extend this count to cubic sites.

## Exact statement

The sequence begins at $n=0$ with $a(0)=1$. For $n\ge1$ let $L=\lfloor n/2\rfloor$, $R=\lceil n/2\rceil$ and let $w$ repeat $0,1,2,3,2,1$ from index zero. Then

$$
8a(n)=21n^2+16-3(R-L)^2-2(w(L)^2+w(R)^2).
$$

In particular $a(n+12)-a(n)=63n+378$ for $n\ge1$. Taking second differences yields the rule recorded by James Baker for $n\ge15$.

$$
a(n)=2a(n-1)-a(n-2)+a(n-12)-2a(n-13)+a(n-14).
$$

## Try it in Python

From the repository root, with Python 3 and no additional modules, run

```sh
python3 -c 'from audit.check import count; print(count(7), count(1000000))'
```

Expected output is `127 2625000000000`. The function uses integer arithmetic. It does not visit each atom.

To independently count actual sites by breadth-first search, run

```sh
python3 audit/check.py
```

[The check](audit/check.py) starts with the letters and bond directions. It uses no closed formula to generate neighbors. It compares 51 published values, checks every shell from 0 to 100, tests four other hexagonal roots through distance 30 and detects two non-hexagonal substitutions. It also tests 3C, 2H and 4H controls and the index-14 failure. The 4H control starts at a hexagonal B site of ABAC and compares all 52 published terms of [A403005](https://oeis.org/A403005) against an offline [data snapshot](audit/data/A403005.txt). A cubic A-site substitution is explicitly rejected. Finite tests check the implementation. The all-distance claim rests on the proof.

## Recheck the proof

A fresh Linux checkout needs Git, Bash, Python 3 and Lean via elan. The toolchain and packages are pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). Fetch the required mathlib cache and run the audit from the root.

```sh
lake exe cache get Mathlib.Tactic.Ring Mathlib.Tactic.Linarith Mathlib.Data.Int.Interval Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Tactic.NormNum
lake env bash audit/verify.sh
```

The [script](audit/verify.sh) freshly compiles all project modules in a temporary directory with warnings treated as errors. It checks the axiom list and runs a [kernel replay](audit/Replay.lean) of the 337 safe, non-partial project declarations against the imported dependencies. It then runs the independent Python checks. Replay uses the same Lean kernel. It is a second check of the proof objects, with no claim of independent human review.

The [original local run](audit/verified.txt), recorded before the December 14 calibration correction, used the pinned source archives and a local Lake package override for dependency locations. Its old 4H control used a cubic A site. That control is replaced in the current code. [GitHub Actions](https://github.com/saiarung27/oeis-a403066/actions/workflows/verify.yml) reruns the full verifier on pushes to main and pull requests, with the Lean toolchain and mathlib revision pinned. The badge reports the actual run status. The target depends on the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. The origin is proved hexagonal without axioms.

| Where to inspect | Obligation |
|---|---|
| [Geometry](Crystal/Geometry.lean) | Exact walk endpoints, shortest paths and coordinate changes |
| [Counting](Crystal/Counting.lean) | Number of positions in a plane |
| [Shell](Crystal/Shell.lean) | Shell construction, subtraction and summation over heights |
| [Formula](Crystal/Formula.lean) | Closed expression, twelve-step jumps, recurrence and exceptional index |
| [Network](Crystal/Network.lean) | Original letters, bond choices, distances and equality to the counted sets |
| [HexSites](Crystal/HexSites.lean) | All hexagonal roots and final theorem `Crystal.A403066` |
| [Entry point](Crystal.lean) | Printed assumptions and a check at distance 1,000,000 |

To rebuild the illustrated guide, use Python with ReportLab 4, Lato and DejaVu Sans. Set `GUIDE_FONTS` if the fonts are outside `/usr/share/fonts`. The proof renderer uses Pandoc 3.1.11.1 and the Typst 0.15.2 Python package.

```sh
python3 docs/draw_guide.py Guide.pdf
python3 docs/render_proof.py Proof.pdf
```

## Attribution and remaining review

This is a public AI-assisted research note offered for review. James Baker supplied the sequence, program and empirical recurrence in [A403066](https://oeis.org/A403066) ([revision history](https://oeis.org/history?seq=A403066)). The present proof was developed independently. **Priority is uncleared.** Pages 333–335 of [O’Keeffe (1991)](https://doi.org/10.1021/cm00014a025) were unavailable for comparison. The [related 2H entry](https://oeis.org/A008264) cites that paper. A citation for another stacking does not establish what the paper says about 6H.

Human review should compare the definition of `bond`, `isHex` and `distanceIs` with the OEIS model, reproduce the proof checks and verify the attribution. The [OEIS guidance on AI-assisted proofs](https://oeis.org/wiki/Use_of_AI_for_OEIS_Submissions) favors a minimal update preserving the existing observation with an accessible proof link and formal verification. The submitter must understand the result and write any OEIS comment personally.

**OEIS submission, December 14, 2026.** [Revision 6](https://oeis.org/history/view?seq=A403066&v=6) added the Zenodo citation to the draft Links section. In [revision 7](https://oeis.org/history/view?seq=A403066&v=7), the change was submitted for editorial review with status `proposed`. The original recurrence, data and authorship are unchanged. See the [submitted reference](docs/OEIS-Reference.md).

## Relation to established theory

[Nakamura, Sakamoto, Mase and Nakagawa (2021)](https://doi.org/10.1107/S2053273320016769), *Coordination sequences of crystals are of quasi-polynomial type*, Acta Crystallographica A **77**, 138–148, Theorems 1.1 and 2.2, establish eventual quasi-polynomial behavior and rational generating functions for periodic crystal graphs. This already guarantees an eventual recurrence. The work here supplies an explicit formula from distance 1, the particular twelve-step jump and the sharp starting index of 15, with a Lean verification. Priority for these specific results remains uncleared.

The [review response](docs/Review.md) records the corrected calibration and the latest OEIS history check. I used Claude as an additional AI-assisted reviewer. Its review reported a separate build, mutation tests and geometric verification. I have not independently reproduced every reported test.

## License

The text, diagrams, formal proofs and verification scripts in this repository are licensed under CC BY 4.0, the same license as the archived version on Zenodo. See [LICENSE](LICENSE). Third-party works and tools keep their own licenses.
