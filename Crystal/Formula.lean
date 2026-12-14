import Crystal.Shell

/-! A closed formula, a twelve-step growth identity, and the empirical
recurrence including the sharp starting index. -/
namespace Crystal
open Finset
set_option maxHeartbeats 1000000

def correction (n : ℤ) : ℤ := 16 - 3*(n%2)^2 -
    2*((wave (n/2))^2 + (wave ((n+1)/2))^2)

theorem cycle (n : ℤ) : correction (n+12) = correction n := by
  unfold correction
  rw [show (n+12)%2 = n%2 by omega, show (n+12)/2 = n/2+6 by omega,
      show (n+12+1)/2 = (n+1)/2+6 by omega,periodic,periodic]

theorem origin : a 0 = 1 := by
  have eq : shell 0 = {(0,0,0)} := by
    ext ⟨h,x,y⟩
    simp [shell_spec, shortest, walk]
  simp [a,eq,size]

theorem closed (n : ℕ) (hn : 0 < n) :
    8*a n = 21*(n : ℤ)^2 + correction n := by
  have t := splitShell n hn
  let z : ℤ := n
  let l := z/2
  let r := (z+1)/2
  have s : l + r = z := by unfold l r; omega
  have d : r - l = z%2 := by unfold l r; omega
  change 4*a n = cap r + cap l + 6*(2*(z-1)*z - (r-1)*r - l*(l-1)) at t
  change 8*a n = 21*z^2 + (16 - 3*(z%2)^2 - 2*((wave l)^2 + (wave r)^2))
  rw [← d, ← s]
  rw [← s] at t
  unfold cap at t
  linarith only [t]

theorem stride (n : ℕ) (hn : 0 < n) :
    a (n+12) = a n + 63*(n : ℤ) + 378 := by
  have h := closed (n+12) (by omega)
  rw [Nat.cast_add, show ((12 : ℕ) : ℤ) = 12 by rfl,cycle] at h
  linarith only [h,closed n hn]

def rule (f : ℕ → ℤ) (n : ℕ) : Prop :=
  f n = 2*f (n-1) - f (n-2) + f (n-12) - 2*f (n-13) + f (n-14)

/-- The OEIS recurrence for every stated index. -/
theorem recurrence (n : ℕ) (hn : 15 ≤ n) : rule a n := by
  have h := stride (n-12) (by omega)
  have g := stride (n-13) (by omega)
  have f := stride (n-14) (by omega)
  rw [show n-12+12 = n by omega, Int.natCast_sub (by omega : 12 ≤ n)] at h
  rw [show n-13+12 = n-1 by omega, Int.natCast_sub (by omega : 13 ≤ n)] at g
  rw [show n-14+12 = n-2 by omega, Int.natCast_sub (by omega : 14 ≤ n)] at f
  unfold rule
  omega

theorem boundary : ¬rule a 14 := by
  have t (n : ℕ) (h : 0 < n) := closed n h
  have c1 : 8*a 1 = 32 := (t 1 (by decide)).trans (by decide)
  have c2 : 8*a 2 = 96 := (t 2 (by decide)).trans (by decide)
  have c12 : 8*a 12 = 3040 := (t 12 (by decide)).trans (by decide)
  have c13 : 8*a 13 = 3560 := (t 13 (by decide)).trans (by decide)
  have c14 : 8*a 14 = 4128 := (t 14 (by decide)).trans (by decide)
  change ¬(a 14 = 2*a 13 - a 12 + a 2 - 2*a 1 + a 0)
  rw [origin]
  omega

end Crystal
