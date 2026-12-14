import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The ABCACB crystal in integer coordinates. The starting site is the
lower atom of bilayer zero. Heights run through all of ℤ, without wrapping. -/
namespace Crystal
set_option maxHeartbeats 800000

/-- The lifted stacking word ...012321012321... . -/
def wave (k : ℤ) : ℤ := if k % 6 ≤ 3 then k % 6 else 6 - k % 6

theorem periodic (k : ℤ) : wave (k + 6) = wave k := by
  unfold wave
  rw [Int.add_emod_right]

theorem mirror (k : ℤ) : wave (-k) = wave k := by
  unfold wave
  split_ifs <;> omega

theorem wave_step (k : ℤ) : wave (k+1) = wave k + 1 ∨ wave (k+1) = wave k - 1 := by
  unfold wave
  split_ifs <;> omega

def S (h : ℤ) := wave (h / 2)
def D (h : ℤ) := if h ≥ 0 then (h+1)/2 else -((h+1)/2)

/-- A point in plane h represents raw coordinates (S h - 3*x, S h - 3*y).
If d = 0 the bond is vertical. Otherwise these are the three slanted bonds. -/
def move (d x y u v : ℤ) : Prop :=
  (u = x ∧ v = y) ∨ (u = x+d ∧ v = y) ∨ (u = x ∧ v = y+d)

def edge (h x y g u v : ℤ) : Prop :=
  (g = h+1 ∨ g = h-1) ∧ move (S g - S h) x y u v

/-- Walks have exactly n edges. Vertices may be revisited. -/
def walk : ℕ → ℤ → ℤ → ℤ → Prop
  | 0, h, x, y => h = 0 ∧ x = 0 ∧ y = 0
  | n+1, h, x, y => ∃ g u v, walk n g u v ∧ edge g u v h x y

def level (n h : ℤ) : Prop := -n ≤ h ∧ h ≤ n ∧ (n-h) % 2 = 0
def A (n h : ℤ) := (n - D h + S h) / 2
def B (n h : ℤ) := (n - D h - S h) / 2

def hex (a b x y : ℤ) : Prop :=
  -b ≤ x ∧ x ≤ a ∧ -b ≤ y ∧ y ≤ a ∧ -b ≤ x+y ∧ x+y ≤ a

theorem allowances {n h : ℤ} (e : level n h) :
    0 ≤ A n h ∧ 0 ≤ B n h ∧ A n h + B n h = n - D h ∧ A n h - B n h = S h := by
  unfold level at e
  unfold A B D S wave
  split_ifs <;> omega

theorem nextPlane {g h : ℤ} (e : h = g+1 ∨ h = g-1) :
    (S h = S g ∧ (D h = D g + 1 ∨ D h = D g - 1)) ∨
    ((S h = S g + 1 ∨ S h = S g - 1) ∧ D h = D g) := by
  unfold S
  rcases (show h / 2 = g / 2 ∨ h / 2 = g / 2 + 1 ∨ g / 2 = h / 2 + 1 by omega) with t|t|t
  · left
    exact ⟨congrArg wave t, by unfold D; split_ifs <;> omega⟩
  · right
    exact ⟨by rw [t]; exact wave_step _, by unfold D; split_ifs <;> omega⟩
  · right
    exact ⟨by rw [t]; have := wave_step (h / 2); omega, by unfold D; split_ifs <;> omega⟩

theorem grow {a b x y u v : ℤ} (p : hex a b x y) (m : move 1 x y u v) :
    hex (a+1) b u v := by unfold hex at *; unfold move at m; omega

theorem shrink {a b x y : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : hex (a+1) b x y) :
    ∃ u v, hex a b u v ∧ move 1 u v x y := by
  by_cases q : hex a b x y
  · exact ⟨x,y,q,Or.inl ⟨rfl,rfl⟩⟩
  by_cases r : hex a b (x-1) y
  · exact ⟨x-1,y,r,Or.inr (Or.inl ⟨by omega, rfl⟩)⟩
  exact ⟨x,y-1,by unfold hex at *; omega,Or.inr (Or.inr ⟨rfl,by omega⟩)⟩

theorem flipHex {a b x y : ℤ} (t : hex a b x y) : hex b a (-x) (-y) := by
  unfold hex at *
  omega

theorem shrinkNeg {a b x y : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : hex a (b+1) x y) :
    ∃ u v, hex a b u v ∧ move (-1) u v x y := by
  obtain ⟨u,v,q,m⟩ := shrink hb ha (flipHex p)
  exact ⟨-u,-v,flipHex q,by unfold move at *; omega⟩

theorem stepBound {n g u v h x y : ℤ} (e : level n g) (r : hex (A n g) (B n g) u v)
    (s : edge g u v h x y) : level (n+1) h ∧ hex (A (n+1) h) (B (n+1) h) x y := by
  obtain ⟨w,m⟩ := s
  have l : level (n+1) h := by unfold level at *; omega
  refine ⟨l,?_⟩
  have a := allowances e
  have b := allowances l
  have d := nextPlane w
  unfold move at m
  unfold hex at *
  omega

/-- Choose an inward predecessor. At height zero the last edge comes from
height -1, so even the central plane uses a slanted step in this case. -/
theorem predecessor {n h x y : ℤ} (hn : 0 ≤ n) (l : level (n+1) h)
    (r : hex (A (n+1) h) (B (n+1) h) x y) :
    ∃ g u v, (level n g ∧ hex (A n g) (B n g) u v) ∧ edge g u v h x y := by
  let g := if h ≥ 0 then h-1 else h+1
  have w : h = g+1 ∨ h = g-1 := by unfold g; split <;> omega
  have e : level n g := by unfold level at *; unfold g; split <;> omega
  have inward : D g ≤ D h := by unfold D g; split_ifs <;> omega
  have a := allowances e
  have b := allowances l
  rcases nextPlane w with ⟨t,d⟩|⟨t|t,d⟩
  · rw [show A (n+1) h = A n g by omega, show B (n+1) h = B n g by omega] at r
    exact ⟨g,x,y,⟨e,r⟩,w,Or.inl ⟨rfl,rfl⟩⟩
  · rw [show A (n+1) h = A n g + 1 by omega, show B (n+1) h = B n g by omega] at r
    obtain ⟨u,v,q,m⟩ := shrink a.1 a.2.1 r
    exact ⟨g,u,v,⟨e,q⟩,w,by rw [show S h - S g = 1 by omega]; exact m⟩
  · rw [show A (n+1) h = A n g by omega, show B (n+1) h = B n g + 1 by omega] at r
    obtain ⟨u,v,q,m⟩ := shrinkNeg a.1 a.2.1 r
    exact ⟨g,u,v,⟨e,q⟩,w,by rw [show S h - S g = -1 by omega]; exact m⟩

theorem reachable (n : ℕ) (h x y : ℤ) :
    walk n h x y ↔ level n h ∧ hex (A n h) (B n h) x y := by
  induction n generalizing h x y with
  | zero =>
    rw [walk, Nat.cast_zero]
    constructor
    · rintro ⟨rfl,rfl,rfl⟩
      simp [level,hex,A,B,S,D,wave]
    · rintro ⟨l,p⟩
      have : h = 0 := by unfold level at l; omega
      subst h
      simp [hex,A,B,S,D,wave] at p
      omega
  | succ n ih =>
    rw [walk, Nat.cast_succ]
    simp only [ih]
    constructor
    · rintro ⟨g,u,v,⟨e,r⟩,s⟩
      exact stepBound e r s
    · rintro ⟨l,p⟩
      exact predecessor (by omega) l p

/-- Any walk can be padded by two steps. -/
theorem pad {n m : ℕ} {h x y : ℤ} (p : walk n h x y) (le : n ≤ m)
    (par : ((m : ℤ)-n)%2 = 0) : walk m h x y := by
  rw [reachable] at *
  unfold level hex A B at *
  omega

def shortest (n : ℕ) (h x y : ℤ) := walk n h x y ∧ ∀ m < n, ¬ walk m h x y

theorem firstVisit (n : ℕ) (h x y : ℤ) :
    shortest n h x y ↔ walk n h x y ∧ (2 ≤ n → ¬walk (n-2) h x y) := by
  constructor
  · exact fun ⟨p,q⟩ => ⟨p,fun hn => q _ (by omega)⟩
  · rintro ⟨p,q⟩
    refine ⟨p,?_⟩
    intro m lt w
    have l := ((reachable n h x y).mp p).1
    have e := ((reachable m h x y).mp w).1
    unfold level at l e
    exact q (by omega) (pad w (by omega) (by omega))

/-- The integer planar direction vectors of the OEIS program.
For d = 0 all three choices agree. -/
def rawMove (d X Y U V : ℤ) : Prop :=
  (U = X+d ∧ V = Y+d) ∨ (U = X-2*d ∧ V = Y+d) ∨ (U = X+d ∧ V = Y-2*d)

theorem rawEquiv (h g x y u v : ℤ) :
    move (S g - S h) x y u v ↔ rawMove (S g - S h)
      (S h - 3*x) (S h - 3*y) (S g - 3*u) (S g - 3*v) := by
  unfold move rawMove
  omega


end Crystal
