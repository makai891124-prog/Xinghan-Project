import RimProbePivot

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {f : V → Hue}
variable {u : Fin 10 → V} {P : Fin 10 → Fin 10 → Prop}


variable {t : Deca}

variable {X Y Z : Tag} {i j : Fin 10}

lemma Lines.named_arc (h : Lines t P) (d : P i j) (e : ∀ v, arcTag t i j v = X v) :
    intactTag P X := (funext e) ▸ h.protected d

lemma whole_three (a : intactTag P X) (b : intactTag P Y) (c : intactTag P Z)
    {M : Tag} (e : ∀ v, (M v = true ↔ X v = true ∨ Y v = true ∨ Z v = true)) :
    intactTag P M := fun i j d v => (e j).mpr ((e i).mp v |>.imp (a d) (fun r => r.imp (b d) (c d)))

/-- A connection from 3 to the last run separates two pairs of positions.
    If 2 and 4 cannot move individually both pairs must connect. -/
lemma pass0202121232 : ¬Stalled (ten q0 q2 q0 q2 q1 q2 q1 q2 q3 q2) := by
  have x2 : ¬Stalled (shadeTag (ten false false true false false false false false false false) (ten q0 q2 q0 q2 q1 q2 q1 q2 q3 q2)) := by
    intro bad
    apply bad.obstruction
    refine ⟨q2,q3,q0,q3,q0,q1,?_⟩
    unfold Crown wedge
    decide
  have x3 : ¬Stalled (shadeTag (ten false false false true false false false false false false) (ten q0 q2 q0 q2 q1 q2 q1 q2 q3 q2)) := by
    intro bad
    have v := bad.turn.reverse.renamed
      (perm6 q0 q3 q1 q2 (palette q0 q2 q3 q1) ⟨rfl,rfl,rfl,rfl⟩)
    apply pass0101213132
    exact v.change_ten (ten_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have x4 : ¬Stalled (shadeTag (ten false false false false true false false false false false) (ten q0 q2 q0 q2 q1 q2 q1 q2 q3 q2)) := by
    intro bad
    apply bad.obstruction
    refine ⟨q2,q3,q1,q3,q0,q1,?_⟩
    unfold Crown wedge
    decide
  have x0125 : ¬Stalled (shadeTag (ten true true true false false true false false false false) (ten q0 q2 q0 q2 q1 q2 q1 q2 q3 q2)) := by
    intro bad
    have v := bad.renamed
      (perm6 q3 q0 q2 q1 (palette q1 q3 q2 q0) ⟨rfl,rfl,rfl,rfl⟩)
    apply pass0102010212
    exact v.change_ten (ten_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  intro a
  obtain ⟨P,h⟩ := a.snag
  obtain ⟨j,b,k⟩ := h.single (a:=3) (by decide) x3
  have q : j = 1 ∨ j = 5 ∨ (j = 7 ∨ j = 8 ∨ j = 9) :=
    (show ∀ i, i ≠ 3 → ((ten q0 q2 q0 q2 q1 q2 q1 q2 q3 q2) i).1 = ((ten q0 q2 q0 q2 q1 q2 q1 q2 q3 q2) 3).1 →
      i = 1 ∨ i = 5 ∨ (i = 7 ∨ i = 8 ∨ i = 9) by decide) _ k (h.bit b).symm
  rcases q with rfl|rfl|last
  · exact x2 (h.halt (h.disk.eqv.symm b) (funext (by decide)))
  · exact x4 (h.halt b (funext (by decide)))
  have left : intactTag P (ten true false true false false false false false false false) := by
    rcases last with rfl|rfl|rfl <;> exact h.named_arc (h.disk.eqv.symm b) (by decide)
  have right : intactTag P (ten false false false false true false true false false false) := by
    rcases last with rfl|rfl|rfl <;> exact h.named_arc b (by decide)
  obtain ⟨r,v,s⟩ := h.single (a:=2) (by decide) x2
  obtain ⟨p,w,d⟩ := h.single (a:=4) (by decide) x4
  have rv : r = 0 :=
    (show ∀ i, i ≠ 2 → (ten true false true false false false false false false false) i = true → i = 0 by decide) _ s (left v rfl)
  have pw : p = 6 :=
    (show ∀ i, i ≠ 4 → (ten false false false false true false true false false false) i = true → i = 6 by decide) _ d (right w rfl)
  subst r p
  have mid : intactTag P (ten false true false false false false false false false false) := h.named_arc (h.disk.eqv.symm v) (by decide)
  have far : intactTag P (ten false false false false false true false false false false) := h.named_arc w (by decide)
  exact x0125 (h.trap _ (whole_three left mid far (by decide)))

lemma pass0202023232 : ¬Stalled (ten q0 q2 q0 q2 q0 q2 q3 q2 q3 q2) := by
  have x0 : ¬Stalled (shadeTag (ten true false false false false false false false false false) (ten q0 q2 q0 q2 q0 q2 q3 q2 q3 q2)) := by
    intro bad
    have v := bad.turn.renamed
      (perm6 q0 q3 q2 q1 (palette q0 q3 q2 q1) ⟨rfl,rfl,rfl,rfl⟩)
    apply pass0202121232
    exact v.change_ten (ten_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have x4 : ¬Stalled (shadeTag (ten false false false false true false false false false false) (ten q0 q2 q0 q2 q0 q2 q3 q2 q3 q2)) := by
    intro bad
    have v := bad.turn.reverse.renamed
      (perm6 q0 q3 q2 q1 (palette q0 q3 q2 q1) ⟨rfl,rfl,rfl,rfl⟩)
    apply pass0202121232
    exact v.change_ten (ten_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have x56789 : ¬Stalled (shadeTag (ten false false false false false true true true true true) (ten q0 q2 q0 q2 q0 q2 q3 q2 q3 q2)) := by
    intro bad
    have v := bad.renamed
      (perm6 q0 q3 q1 q2 (palette q0 q2 q3 q1) ⟨rfl,rfl,rfl,rfl⟩)
    apply pass0101021212
    exact v.change_ten (ten_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  exact pivot_run (by decide) x56789 x4 x0

end Frontier

end Xinghan.Plane
