import Crystal.Network

/-! All hexagonal sites, including the other side of a bilayer. -/
namespace Crystal
open Finset
set_option maxHeartbeats 1000000

/-- The two neighboring bilayers have equal letters. The two planar coordinates
are in the residue class specified by the letter of the central bilayer. -/
def isHex (p : Site) : Prop :=
  letter (p.1/2 - 1) = letter (p.1/2 + 1) ∧
  p.2.1 % 3 = letter (p.1/2) ∧ p.2.2 % 3 = letter (p.1/2)

theorem origin_hex : isHex O := by
  unfold isHex O
  decide

def heightAt (r : Site) (h : ℤ) :=
  if r.1 % 2 = 0 then r.1+h else r.1-h

def orient (r : Site) (x : ℤ) := if (r.1/2) % 6 = 0 then x else -x

/-- A translation, possibly reversing height and/or the in-plane axes. -/
def shift (r p : Site) : Site :=
  (heightAt r p.1, r.2.1 + orient r p.2.1, r.2.2 + orient r p.2.2)

theorem shift_zero (r : Site) : shift r O = r := by
  simp [shift,O,orient,heightAt]

theorem shift_inj (r : Site) : Function.Injective (shift r) := by
  rintro ⟨h,x,y⟩ ⟨g,u,v⟩ t
  simp only [shift, heightAt, orient, Prod.mk.injEq] at t ⊢
  split_ifs at t <;> omega

theorem shift_onto (r : Site) : Function.Surjective (shift r) := by
  rintro ⟨h,x,y⟩
  refine ⟨(if r.1 % 2 = 0 then h-r.1 else r.1-h,
    orient r (x-r.2.1), orient r (y-r.2.2)),?_⟩
  simp only [shift,heightAt,orient,Prod.mk.injEq]
  split_ifs <;> omega

theorem waveShift (k t : ℤ) (e : k%3 = 0) :
    wave (k+t) = if k%6 = 0 then wave t else 3 - wave t := by
  unfold wave
  split_ifs <;> omega

theorem liftShift {r : Site} (hr : isHex r) (h : ℤ) :
    S (heightAt r h) = if (r.1/2) % 6 = 0 then S h else 3 - S h := by
  have t := (hexSites _).mp hr.1
  unfold S heightAt
  split
  · rw [show (r.1+h)/2 = r.1/2+h/2 by omega,waveShift _ _ t]
  · rw [show (r.1-h)/2 = r.1/2+ -(h/2) by omega,waveShift _ _ t,mirror]

theorem bondShift {r : Site} (hr : isHex r) (p q : Site) :
    bond (shift r p) (shift r q) ↔ bond p q := by
  unfold bond
  simp only [shift]
  have e : (heightAt r q.1 = heightAt r p.1 + 1 ∨ heightAt r q.1 = heightAt r p.1 - 1) ↔
           (q.1 = p.1 + 1 ∨ q.1 = p.1 - 1) := by
    unfold heightAt
    split <;> omega
  by_cases d : q.1 = p.1 + 1 ∨ q.1 = p.1 - 1
  · rw [slip_lift (e.mpr d),slip_lift d,e,liftShift hr,liftShift hr]
    simp only [d,true_and,orient,rawMove]
    split <;> omega
  · simp only [e,d,false_and]

theorem pathShift {r : Site} (hr : isHex r) (n : ℕ) (p : Site) :
    path r n (shift r p) ↔ path O n p := by
  induction n generalizing p with
  | zero =>
    rw [path,path]
    exact ⟨fun e => shift_inj r (e.trans (shift_zero r).symm),
           fun e => by rw [e,shift_zero]⟩
  | succ n ih =>
    rw [path,path]
    constructor
    · rintro ⟨q,m,b⟩
      obtain ⟨u,rfl⟩ := shift_onto r q
      exact ⟨u,(ih _).mp m,(bondShift hr ..).mp b⟩
    · rintro ⟨u,m,b⟩
      exact ⟨shift r u,(ih _).mpr m,(bondShift hr ..).mpr b⟩

/-- An arbitrary enumeration of *all and only* the shortest-distance sites.
The statement of the main theorem makes no reference to our counting algorithm. -/
def Counts (r : Site) (f : ℕ → ℤ) : Prop :=
  ∀ n, ∃ t : Finset Site, (∀ p, p ∈ t ↔ distanceIs r n p) ∧ (t.card : ℤ) = f n

theorem existsCount {r : Site} (hr : isHex r) : Counts r a := by
  intro n
  refine ⟨(rawShell n).image (shift r),?_,?_⟩
  · intro p
    obtain ⟨q,rfl⟩ := shift_onto r p
    have e : shift r q ∈ (rawShell n).image (shift r) ↔ q ∈ rawShell n := by
      rw [mem_image]
      exact ⟨by rintro ⟨u,m,h⟩; rwa [← shift_inj r h],fun m => ⟨q,m,rfl⟩⟩
    rw [e,raw_spec]
    simp only [distanceIs,pathShift hr]
  · rw [card_image_of_injective _ (shift_inj r)]
    exact raw_size n

theorem uniqueCount {r : Site} {f : ℕ → ℤ} (hr : isHex r) (hf : Counts r f) : f = a := by
  funext n
  obtain ⟨s,m,u⟩ := hf n
  obtain ⟨t,p,v⟩ := existsCount hr n
  have e : s = t := by ext z; rw [m,p]
  rw [← u,← v,e]

/-- Nonvacuous, and in the raw network: every hexagonal root has a finite
shell at each distance, and every exact count satisfies precisely this rule. -/
theorem A403066 (r : Site) (hr : isHex r) :
    (∃ f, Counts r f) ∧ ∀ f, Counts r f →
      (f 0 = 1 ∧ (∀ n : ℕ, 0 < n → 8*f n = 21*(n : ℤ)^2 + correction n) ∧
       (∀ n : ℕ, 15 ≤ n →
        f n = 2*f (n-1) - f (n-2) + f (n-12) - 2*f (n-13) + f (n-14)) ∧
       f 14 ≠ 2*f 13 - f 12 + f 2 - 2*f 1 + f 0) := by
  refine ⟨⟨a,existsCount hr⟩,?_⟩
  intro f hf
  rw [uniqueCount hr hf]
  exact ⟨origin,closed,recurrence,boundary⟩

end Crystal
