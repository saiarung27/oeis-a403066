import Crystal.Counting

/-! From shortest paths to a closed count of a complete shell. -/
namespace Crystal
open Finset
set_option maxHeartbeats 800000

theorem slice_spec {n : ℕ} {h : ℤ} (l : level n h) (x y : ℤ) :
    (x,y) ∈ slice n h ↔ shortest n h x y := by
  rw [firstVisit,reachable]
  simp only [l, true_and]
  unfold slice
  split
  · rename_i e
    rw [inRegion]
    exact ⟨fun p => ⟨p,fun t q => by
      have w := ((reachable _ _ _ _).mp q).1
      unfold level at w
      omega⟩,And.left⟩
  · rename_i e
    have hn : 2 ≤ n := by unfold level at l; omega
    have m : level ((n-2 : ℕ) : ℤ) h := by unfold level at *; omega
    rw [mem_sdiff, inRegion, inRegion, reachable,
        show A ((n-2 : ℕ) : ℤ) h = A n h - 1 by unfold A; omega,
        show B ((n-2 : ℕ) : ℤ) h = B n h - 1 by unfold B; omega]
    simp only [m,hn,true_and,true_implies]

/-- At walk length n the allowed heights are 2*i - n%2. -/
def H (n i : ℤ) : ℤ := 2*i-n%2
def planes (n : ℤ) := Icc (-(n/2)) ((n+1)/2)

theorem valid {n i : ℤ} (m : i ∈ planes n) : level n (H n i) := by
  rw [planes, mem_Icc] at m
  unfold level H
  omega

theorem charge (n i : ℤ) : D (H n i) = mag i := by
  unfold D H mag
  split_ifs <;> omega

abbrev Site := ℤ × ℤ × ℤ

def position (n : ℤ) (p : Site) : Site := (H n p.1, p.2)

theorem position_inj (n : ℤ) : Function.Injective (position n) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ t
  simp only [position, H, Prod.mk.injEq] at t ⊢
  exact ⟨by omega,t.2⟩

def shell (n : ℕ) : Finset Site :=
  (rows (planes n) fun i => slice n (H n i)).image (position n)

theorem shell_spec (n : ℕ) (h x y : ℤ) :
    (h,x,y) ∈ shell n ↔ shortest n h x y := by
  rw [shell,mem_image]
  constructor
  · rintro ⟨⟨i,u,v⟩,m,t⟩
    simp only [position,Prod.mk.injEq] at t
    obtain ⟨rfl,rfl,rfl⟩ := t
    rw [inRows] at m
    exact (slice_spec (valid m.1) u v).mp m.2
  · intro t
    have l := ((reachable n h x y).mp t.1).1
    unfold level at l
    have e : H n ((h+1)/2) = h := by unfold H; omega
    refine ⟨((h+1)/2,x,y),?_,?_⟩
    · rw [inRows,e,slice_spec l]
      exact ⟨by rw [planes,mem_Icc]; omega,t⟩
    · simp only [position,e]

/-- Integer-valued to avoid truncated subtraction in the recurrence. -/
def a (n : ℕ) : ℤ := size (shell n)

theorem decompose (n : ℕ) :
    a n = ∑ i ∈ planes n, size (slice n (H n i)) := by
  unfold a shell size
  rw [card_image_of_injective _ (position_inj n)]
  exact sizeRows _ _

def cap (t : ℤ) : ℤ := 3*t^2 + 6*t + 4 - (wave t)^2

theorem ends {n : ℤ} (hn : 0 < n) :
    4 * size (slice n (H n (-(n/2)))) = cap ((n+1)/2) ∧
    4 * size (slice n (H n ((n+1)/2))) = cap (n/2) := by
  have u : H n (-(n/2)) = -n := by unfold H; omega
  have v : H n ((n+1)/2) = n := by unfold H; omega
  rw [u,v, exterior (by unfold level; omega : level n (-n)) (Or.inr rfl),
      exterior (by unfold level; omega : level n n) (Or.inl rfl)]
  have b : n - D (-n) = (n+1)/2 := by unfold D; split <;> omega
  have c : n - D n = n/2 := by unfold D; split <;> omega
  have f : S (-n) = wave ((n+1)/2) := by
    unfold S
    rw [show (-n)/2 = -((n+1)/2) by omega,mirror]
  rw [b,c,f]
  exact ⟨rfl,rfl⟩

theorem timesThree (I : Finset ℤ) (f : ℤ → ℤ) :
    3 * ∑ i ∈ I, f i = ∑ i ∈ I, 3 * f i := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert x I h ih => rw [sum_insert h,sum_insert h,mul_add,ih]

theorem splitShell (n : ℕ) (hn : 0 < n) :
    4*a n = cap (((n : ℤ)+1)/2) + cap ((n : ℤ)/2)
       + 6*(2*((n : ℤ)-1)*n - (((n : ℤ)+1)/2-1)*(((n : ℤ)+1)/2)
                            - ((n : ℤ)/2)*((n : ℤ)/2-1)) := by
  let z : ℤ := n
  let l := z/2
  let r := (z+1)/2
  have hz : z > 0 := by unfold z; omega
  have lp : 0 ≤ l := by unfold l; omega
  have rp : 1 ≤ r := by unfold r; omega
  have lr : l+r = z := by unfold l r; omega
  let f := fun i => size (slice z (H z i))
  have e : a n = f (-l) + (f r + ∑ i ∈ Icc (-l+1) (r-1), f i) := by
    rw [decompose]
    change ∑ i ∈ Icc (-l) r, f i = _
    rw [peelLeft f (by omega : -l ≤ r),peelRight f (by omega : -l+1 ≤ r)]
  have inner : (∑ i ∈ Icc (-l+1) (r-1), f i) =
      3 * ∑ i ∈ Icc (-l+1) (r-1), (z-mag i) := by
    rw [timesThree]
    refine sum_congr rfl ?_
    intro i hi
    rw [mem_Icc] at hi
    have lev : level z (H z i) := valid (by rw [planes,mem_Icc]; exact ⟨by change -l ≤ i; omega,by change i ≤ r; omega⟩)
    have mid : ¬(H z i = z ∨ H z i = -z) := by
      unfold H
      unfold l r at hi
      omega
    unfold f
    rw [interior lev mid, charge]
  have t := trapezoid z (-l+1) (r-1) (by omega)
  have q : F (-l) = -l*(l-1) := by
    unfold F
    split
    · have : l = 0 := by omega
      rw [this]; norm_num
    · ring
  rw [show -l+1-1 = -l by ring, q,
      show F (r-1) = (r-1)*(r-1+1) from ite_eq_left (by omega),
      show r-1-(-l+1)+1 = z-1 by omega, sub_add_cancel] at t
  have left : 4 * f (-l) = cap r := (ends hz).1
  have right : 4 * f r = cap l := (ends hz).2
  rw [e,inner]
  change _ = cap r + cap l + 6*(2*(z-1)*z - (r-1)*r - l*(l-1))
  linarith only [t,left,right]

end Crystal
