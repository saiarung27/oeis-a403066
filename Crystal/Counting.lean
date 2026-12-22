import Crystal.Geometry

/-! Counting without multiplicities. A row is a finite interval of integers.
The same disjoint-union lemma will count rows in a plane and planes in a shell. -/
namespace Crystal
open Finset
set_option maxHeartbeats 500000

def size {α : Type} (s : Finset α) : ℤ := s.card

def rows {α : Type} [DecidableEq α] (I : Finset ℤ) (r : ℤ → Finset α) :
    Finset (ℤ × α) := I.biUnion fun k => (r k).image fun p => (k,p)

@[simp] theorem inRows {α : Type} [DecidableEq α] {I : Finset ℤ} {r : ℤ → Finset α}
    {k : ℤ} {p : α} : (k,p) ∈ rows I r ↔ k ∈ I ∧ p ∈ r k := by
  simp [rows]

theorem sizeRows {α : Type} [DecidableEq α] (I : Finset ℤ) (r : ℤ → Finset α) :
    size (rows I r) = ∑ k ∈ I, size (r k) := by
  unfold size rows
  rw [card_biUnion]
  · have hi (k : ℤ) : Function.Injective (fun p : α => (k,p)) :=
      fun _ _ h => (Prod.mk.inj h).2
    simp_rw [card_image_of_injective _ (hi _)]
    induction I using Finset.induction_on with
    | empty => simp
    | @insert a I h ih => rw [sum_insert h, sum_insert h, Nat.cast_add, ih]
  · intro i _ j _ ne
    apply disjoint_left.mpr
    rintro p hp hq
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    obtain ⟨y,_,eq⟩ := mem_image.mp hq
    exact ne (Prod.mk.inj eq.symm).1

theorem peelLeft (f : ℤ → ℤ) {a b : ℤ} (le : a ≤ b) :
    ∑ i ∈ Icc a b, f i = f a + ∑ i ∈ Icc (a+1) b, f i := by
  have eq : Icc a b = insert a (Icc (a+1) b) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  rw [eq, sum_insert (by simp only [mem_Icc]; omega)]

theorem peelRight (f : ℤ → ℤ) {a b : ℤ} (le : a ≤ b) :
    ∑ i ∈ Icc a b, f i = f b + ∑ i ∈ Icc a (b-1), f i := by
  have eq : Icc a b = insert b (Icc a (b-1)) := by
    ext i
    simp only [mem_Icc, mem_insert]
    omega
  rw [eq, sum_insert (by simp only [mem_Icc]; omega)]

/-- Twice the discrete antiderivative of absolute value. -/
def F (t : ℤ) : ℤ := if 0 ≤ t then t*(t+1) else -t*(t+1)
def mag (t : ℤ) : ℤ := if 0 ≤ t then t else -t

theorem Fdiff (t : ℤ) : F t - F (t-1) = 2 * mag t := by
  unfold F mag
  by_cases h : t = 0
  · subst t; norm_num
  split_ifs <;> first | ring1 | omega

/-- A telescoping sum, including the empty interval a = b+1. -/
theorem trapezoid (c l r : ℤ) (h : l ≤ r+1) :
    2 * (∑ i ∈ Icc l r, (c - mag i)) =
      2 * (r-l+1)*c - F r + F (l-1) := by
  by_cases hr : l ≤ r
  · rw [peelRight _ hr, mul_add, trapezoid c l (r-1) (by omega)]
    have e := Fdiff r
    linarith
  · have e : l = r+1 := by omega
    have z : Icc l r = ∅ := by ext i; simp; omega
    rw [z, sum_empty, e, add_sub_cancel_right]
    ring
termination_by (r+1-l).toNat
decreasing_by omega

def region (a b : ℤ) := rows (Icc (-b) a)
    (fun x => Icc (max (-b) (-b-x)) (min a (a-x)))

@[simp] theorem inRegion {a b x y : ℤ} :
    (x,y) ∈ region a b ↔ hex a b x y := by
  simp only [region, inRows, mem_Icc, max_le_iff, le_min_iff, hex]
  omega

theorem area (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    4 * size (region a b) = 3*(a+b)^2 + 6*(a+b) + 4 - (a-b)^2 := by
  have e : size (region a b) = ∑ x ∈ Icc (-b) a, (a+b+1 - mag x) := by
    rw [region, sizeRows]
    refine sum_congr rfl ?_
    intro x hx
    rw [mem_Icc] at hx
    unfold size mag
    rw [Int.card_Icc_of_le]
    · split <;> omega
    · omega
  have t := trapezoid (a+b+1) (-b) a (by omega)
  have f : F (-b-1) = -(-b-1)*(-b-1+1) := ite_eq_right (by omega)
  rw [← e, f, show F a = a*(a+1) from ite_eq_left ha] at t
  linarith

def slice (n h : ℤ) := if h = n ∨ h = -n then region (A n h) (B n h)
    else region (A n h) (B n h) \ region (A n h - 1) (B n h - 1)

theorem exterior {n h : ℤ} (l : level n h) (u : h = n ∨ h = -n) :
    4 * size (slice n h) = 3*(n - D h)^2 + 6*(n - D h) + 4 - (S h)^2 := by
  obtain ⟨a,b,p,q⟩ := allowances l
  rw [slice, ite_eq_left u, area _ _ a b,p,q]

theorem interior {n h : ℤ} (l : level n h) (u : ¬(h = n ∨ h = -n)) :
    size (slice n h) = 3*(n - D h) := by
  obtain ⟨a,b,p,q⟩ := allowances l
  have lh : level (n-2) h := by unfold level at *; omega
  have t := allowances lh
  have a' : 0 ≤ A n h - 1 := by unfold A at *; omega
  have b' : 0 ≤ B n h - 1 := by unfold B at *; omega
  have sub : region (A n h - 1) (B n h - 1) ⊆ region (A n h) (B n h) := by
    rintro ⟨x,y⟩
    simp only [inRegion, hex]
    omega
  have e : size (slice n h) + size (region (A n h - 1) (B n h - 1)) =
      size (region (A n h) (B n h)) := by
    rw [slice, ite_eq_right u]
    unfold size
    rw [← Nat.cast_add, card_sdiff_add_card_eq_card sub]
  rw [← p]
  linarith only [e,area _ _ a b, area _ _ a' b']

end Crystal
