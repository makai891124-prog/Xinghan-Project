import Twins

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


open Shadow (Seat Ink)
open Shadow.Seat
variable {S : Finset V} {x : V}
open Shadow (Word atSeat)
variable {w : Word} {A : Reduction.Graph V} {y : Seat → V} {f : V → Boundary.Color}

/-- The two end colours lie in one pair and the second and fourth
    entries lie in the complementary pair. The middle repeats an end. -/
def PairedView (w : Word) : Prop :=
  w q ≠ w t ∧ w s ≠ w p ∧ (w r = w p ∨ w r = w t)

def tally (P : Prop) : ℕ := if P then 1 else 0

lemma tally_yes {P : Prop} (h : P) : tally P = 1 := ite_eq_left h
lemma tally_no {P : Prop} (h : ¬P) : tally P = 0 := ite_eq_right h

def readings (w : Word) : ℕ := addFive (fun i => tally (PairedView (viewAt w i)))

lemma viewed_twice (w : Word) (i j : Seat) :
    viewAt (viewAt w i) j = viewAt w (atSeat i j) := by
  funext x
  simp only [viewAt,comp_apply,Shadow.reindex]

lemma readings_view (w : Word) (o : Seat) : readings (viewAt w o) = readings w := by
  unfold readings
  conv => rhs; rw [←sum_view _ o]
  simp only [viewed_twice]
  rfl

lemma pair_two (h : CleanRim w) (m : w p = w r) : readings w = 2 := by
  have noQ : ¬PairedView (viewAt w q) := fun e => e.1 m.symm
  have noR : ¬PairedView (viewAt w r) := fun e => e.2.1 m
  have first : PairedView (viewAt w p) ↔ w q ≠ w t :=
    ⟨fun z => z.1,fun z => ⟨z,fun e => h r (m.symm.trans e.symm),Or.inl m.symm⟩⟩
  have last : PairedView (viewAt w s) ↔ w q ≠ w s :=
    ⟨fun z => z.2.1,fun z => ⟨fun e => h t (e.trans m.symm),z,Or.inr m⟩⟩
  have one : PairedView (viewAt w t) ↔ (w q = w t ∨ w q = w s) :=
    ⟨fun z => z.2.2,fun z => ⟨fun e => h r (m.symm.trans e),fun e => h t (e.symm.trans m.symm),z⟩⟩
  unfold readings addFive
  simp only [tally_no noQ,tally_no noR,first,last,one]
  by_cases l : w q = w t
  · have r : w q ≠ w s := fun d => h s (d.symm.trans l)
    simp [tally,l.symm ▸ r,l]
  · by_cases a : w q = w s
    · have b : w s ≠ w t := h s
      simp [tally,a,b]
    · simp [tally,a,l]

theorem two_readings (k : Fixed.Wheel A x y) (h : Fixed.Good A x f) :
    readings (f ∘ y) = 2 := by
  obtain ⟨i,hi⟩ := Fixed.has_merge k h
  have e := pair_two (view_clean (wheel_clean k h) i) (show viewAt (f ∘ y) i p =
    viewAt (f ∘ y) i r from hi)
  rwa [readings_view] at e

theorem paired_exit (h : CleanRim w) (k : PairedView w) :
    Vacancy w ↔ w q = w s := by
  constructor
  · rintro ⟨b,no⟩
    by_contra n
    have d : Kempe.Distinct w p q s t :=
      ⟨h p,k.2.1.symm,(h t).symm,n,k.1,h s⟩
    rcases d.covers b with e|e|e|e
    · exact no p e.symm
    · exact no q e.symm
    · exact no s e.symm
    · exact no t e.symm
  · intro a
    apply three_rim (a:=w p) (b:=w q) (c:=w t)
    intro i
    cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact k.2.2.imp_right Or.inr
    · exact Or.inr (Or.inl a.symm)
    · exact Or.inr (Or.inr rfl)

end Xinghan.Plane
