import SpinReach

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


namespace Spin

variable {a b c d i x y : V} {T : Tables V} {f g : V → Hue}

/-- Two boundary walks, a-i-b and a-c-d-b. -/
structure Pent (R : V → V → Prop) (a c d b i : V) : Prop where
  arc : ArcFour R a c d b
  first : Kempe.Noncrossing R a c b i
  last : Kempe.Noncrossing R b d a i
  near : Kempe.Adj R a i
  far : Kempe.Adj R i b

lemma pent_of_full (t : FullFive R a c d b i) : Pent R a c d b i :=
  ⟨t.arc,t.first,t.last,t.near,t.far⟩

def short (a i b : V) (j : Fin 3) := if j.val = 0 then a else if j.val = 1 then i else b

def long (a c d b : V) (j : Fin 4) :=
  if j.val = 0 then a else if j.val = 1 then c else if j.val = 2 then d else b

lemma step_val {n : ℕ} {p q : Fin n} (h : nextTo p q) : q.val = p.val + 1 := by
  have l := h.1
  have u := h.2 ⟨p.val + 1, by omega⟩ (by simp [Fin.lt_def])
  simp only [Fin.le_def] at u
  omega

lemma short_rim (z : Pent R a c d b i) : RimArc R (short a i b) := by
  constructor
  · intro p q e
    have r := step_val e
    rcases (show (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 2) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact z.near
    · exact z.far
  · intro p q j k h n m
    omega

lemma long_rim (z : Pent R a c d b i) : RimArc R (long a c d b) := by
  constructor
  · intro p q e
    have r := step_val e
    rcases (show (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 2) ∨ (p = 2 ∧ q = 3) by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact z.arc.left
    · exact z.arc.mid
    · exact z.arc.right
  · intro p q j k h n m
    obtain ⟨rfl,rfl,rfl,rfl⟩ : p = 0 ∧ q = 1 ∧ j = 2 ∧ k = 3 := by omega
    exact z.arc.order

lemma proper_diff (h : Kempe.Proper R f) (e : Kempe.Adj R x y) : f x ≠ f y :=
  e.elim (fun t => h t) (fun t => (h t).symm)

end Spin

end Xinghan.Plane
