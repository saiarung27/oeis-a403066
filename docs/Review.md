# Review response

December 14, 2026 · AI-assisted verification and revision record

The user supplied a review produced with Claude. It reports a successful fresh build with Lean 4.19.0 and pinned mathlib, rejection of two deliberately changed proofs, a separate geometric count through distance 60, and Python enumeration through distance 200. The reviewer's build logs and geometric-search source are not part of this repository. Those reported checks should be distinguished from the reproducible checks provided here. This is an additional AI-assisted review. No independent human peer review is claimed.

## Changes made after checking the findings

- The repository became public with the user's authorization. The README and hand proof now describe it as a public note for review. The earlier private wording was stale.
- The old 4H calibration started at the cubic A site of ABAC and checked eight hard-coded values. The replacement starts at the hexagonal B site `(k, side, X, Y) = (1, 0, 1, 1)` and compares all 52 displayed values of [OEIS A403005](https://oeis.org/A403005). The expected values are stored in [a sourced fixture](../audit/data/A403005.txt). The test checks the site's neighboring letters and explicitly rejects substituting the cubic A site. This changes the Python calibration and leaves all Lean files unchanged.
- The README and proof cite Nakamura, Sakamoto, Mase and Nakagawa, [*Coordination sequences of crystals are of quasi-polynomial type*](https://doi.org/10.1107/S2053273320016769), Acta Crystallographica A 77 (2021), 138–148. Theorems 1.1 and 2.2 establish the general eventual behavior. This note derives the specific formula, twelve-step jump and exact recurrence range. These descriptions do not assert priority for the specific result.
- A [GitHub Actions workflow](../.github/workflows/verify.yml) installs the specified Lean toolchain, fetches pinned dependencies, runs the existing fresh-compilation and kernel-replay audit, and executes the corrected Python checks. The [Actions page](https://github.com/saiarung27/oeis-a403066/actions/workflows/verify.yml) provides the actual outcome.

The [original transcript](../audit/verified.txt) is retained as historical evidence of the earlier local build. The [December 14 Python transcript](../audit/python-verified-2026-12-14.txt) records the updated calibration. Hosted verification has its own dated logs.

## Live OEIS history check

I read the live [A403066 revision history](https://oeis.org/history?seq=A403066) in the browser on December 14, 2026, US Eastern time. Before the citation was submitted, the history showed five revisions. Revision 5, by Michael De Vlieger at December 7, 2026, 09:50:06 EST, changed the status from reviewed to approved. Revision 2, by James Baker on December 1, introduced the empirical recurrence and graph program. No additional entry revision or proof link was visible. The formula still read “Empirical” with the bound `n >= 15`.

The page footer said “Last modified December 14 08:15 EST 2026.” That footer describes the OEIS site. It is not the date of an entry revision. Thus the review's statement that this entry was edited today is not supported by the visible revision trail.

Direct retrieval of the history and 4H b-file returned HTTP 403 in this environment. The history was inspected through its live page. The 4H fixture was transcribed from the published entry's displayed data, without claiming a successful b-file download. Public history cannot exclude private or pending correspondence.

## Remaining limits

The full O'Keeffe 1991 paper remains unavailable for comparison. Priority is uncleared. Publication of this repository does not certify originality or OEIS acceptance. The [Zenodo archive](https://doi.org/10.5281/zenodo.25194452) was published on December 14, 2026. It preserves source commit `885dd175dca0520fff5eeb1855d13e4cc3de3258` with the proof and guide.

On December 14, 2026, [revision 6](https://oeis.org/history/view?seq=A403066&v=6) added only the Zenodo citation to the draft. In [revision 7](https://oeis.org/history/view?seq=A403066&v=7) the status changed to `proposed`, awaiting editorial review. No comment, formula, program or sequence term changed.
