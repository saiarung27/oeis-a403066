import Crystal.HexSites

/-! Audit entry point. Run with Lean 4.19.0 and mathlib v4.19.0. -/
#print Crystal.letter
#print Crystal.bond
#print Crystal.path
#print Crystal.distanceIs
#print Crystal.Counts
#check Crystal.origin_hex
#check Crystal.A403066
#print axioms Crystal.origin_hex
#print axioms Crystal.A403066

theorem millionth_shell : Crystal.a 1000000 = 2625000000000 := by
  have h : 8 * Crystal.a 1000000 = 21000000000000 :=
    (Crystal.closed 1000000 (by decide)).trans (by decide)
  omega
