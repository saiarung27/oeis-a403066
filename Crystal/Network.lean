import Crystal.Formula

/-! Independent formulation of the bond graph in the integer coordinates of
OEIS A403066, with a proof that the counted sets are its shortest-distance shells.
Here h = 2*k + u encodes bilayer k and side u (0 lower, 1 upper). -/
namespace Crystal
open Finset
set_option maxHeartbeats 1000000

/-- A, B, C, A, C, B as 0,1,2,0,2,1. -/
def letter (k : ℤ) : ℤ :=
  if k%6 = 0 ∨ k%6 = 3 then 0 else if k%6 = 1 ∨ k%6 = 5 then 1 else 2

theorem hexSites (k : ℤ) : letter (k-1) = letter (k+1) ↔ k%3 = 0 := by
  unfold letter
  split_ifs <;> omega

def eps (k : ℤ) : ℤ := if (letter (k+1) - letter k) % 3 = 1 then 1 else -1
def up (h : ℤ) : ℤ := if h%2 = 0 then 0 else eps (h/2)
def slip (h g : ℤ) : ℤ := if g = h+1 then up h else -up g

def bond (p q : Site) : Prop :=
  (q.1 = p.1+1 ∨ q.1 = p.1-1) ∧
  rawMove (slip p.1 q.1) p.2.1 p.2.2 q.2.1 q.2.2

def path (root : Site) : ℕ → Site → Prop
  | 0, p => p = root
  | n+1, p => ∃ q, path root n q ∧ bond q p

def distanceIs (root : Site) (n : ℕ) (p : Site) : Prop :=
  path root n p ∧ ∀ m < n, ¬path root m p

theorem letter_lift (k : ℤ) : letter k = wave k % 3 := by
  unfold letter wave
  split_ifs <;> omega

theorem eps_lift (k : ℤ) : eps k = wave (k+1) - wave k := by
  unfold eps
  rw [letter_lift,letter_lift]
  have t := wave_step k
  split <;> omega

theorem up_lift (h : ℤ) : up h = S (h+1) - S h := by
  unfold up S
  rw [eps_lift]
  split
  · rw [show (h+1)/2 = h/2 by omega, sub_self]
  · rw [show (h+1)/2 = h/2+1 by omega]

theorem slip_lift {h g : ℤ} (e : g = h+1 ∨ g = h-1) : slip h g = S g - S h := by
  unfold slip
  split
  · subst g; apply up_lift
  · rw [up_lift,show g+1 = h by omega]; omega

def encode (p : Site) : Site := (p.1,S p.1 - 3*p.2.1,S p.1 - 3*p.2.2)
def O : Site := (0,0,0)
theorem encode_inj : Function.Injective encode := by
  rintro ⟨h,x,y⟩ ⟨g,u,v⟩ e
  simp only [encode, Prod.mk.injEq] at e ⊢
  obtain ⟨rfl,t⟩ := e
  exact ⟨rfl,by omega⟩

theorem encode_bond (h x y g u v : ℤ) :
    bond (encode (h,x,y)) (encode (g,u,v)) ↔ edge h x y g u v := by
  simp only [bond,encode,edge]
  by_cases e : g = h+1 ∨ g = h-1
  · rw [slip_lift e, rawEquiv]
  · simp only [e,false_and]

/-- A raw neighbor of an encoded site is itself encoded. -/
theorem liftBond {h x y : ℤ} {p : Site} (e : bond (encode (h,x,y)) p) :
    ∃ u v, encode (p.1,u,v) = p := by
  rcases p with ⟨g,X,Y⟩
  simp only [bond,encode] at e ⊢
  rw [slip_lift e.1] at e
  rcases e.2 with m|m|m
  · exact ⟨x,y,by simp only [Prod.mk.injEq, true_and]; omega⟩
  · exact ⟨x+(S g - S h),y,by simp only [Prod.mk.injEq, true_and]; omega⟩
  · exact ⟨x,y+(S g - S h),by simp only [Prod.mk.injEq, true_and]; omega⟩

theorem path_lift (n : ℕ) {p : Site} (t : path O n p) : ∃ z, encode z = p := by
  induction n generalizing p with
  | zero =>
    rw [path] at t
    exact ⟨O,by rw [t]; decide⟩
  | succ n ih =>
    obtain ⟨q,r,s⟩ := t
    obtain ⟨⟨h,x,y⟩,rfl⟩ := ih r
    obtain ⟨u,v,m⟩ := liftBond s
    exact ⟨_,m⟩

theorem paths (n : ℕ) (h x y : ℤ) : path O n (encode (h,x,y)) ↔ walk n h x y := by
  induction n generalizing h x y with
  | zero =>
    rw [path,walk]
    have e : encode (0,0,0) = O := by decide
    exact ⟨fun t => by simpa only [Prod.mk.injEq] using encode_inj (t.trans e.symm),
      by rintro ⟨rfl,rfl,rfl⟩; exact e⟩
  | succ n ih =>
    rw [path,walk]
    constructor
    · rintro ⟨q,r,s⟩
      obtain ⟨⟨g,u,v⟩,rfl⟩ := path_lift _ r
      exact ⟨g,u,v,(ih _ _ _).mp r,(encode_bond ..).mp s⟩
    · rintro ⟨g,u,v,r,s⟩
      exact ⟨encode (g,u,v),(ih _ _ _).mpr r,(encode_bond ..).mpr s⟩

def rawShell (n : ℕ) := (shell n).image encode

theorem raw_spec (n : ℕ) (p : Site) : p ∈ rawShell n ↔ distanceIs O n p := by
  rw [rawShell,mem_image]
  constructor
  · rintro ⟨⟨h,x,y⟩,m,rfl⟩
    rw [shell_spec] at m
    simpa only [distanceIs,paths,shortest] using (show shortest n h x y from m)
  · intro t
    obtain ⟨⟨h,x,y⟩,rfl⟩ := path_lift _ t.1
    exact ⟨_,by rw [shell_spec]; simpa only [distanceIs,paths,shortest] using t,rfl⟩

theorem raw_size (n : ℕ) : size (rawShell n) = a n := by
  unfold a size rawShell
  rw [card_image_of_injective _ encode_inj]

end Crystal
