import RimProbeRuns

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {f : V → Hue}
variable {u : Fin 10 → V} {P : Fin 10 → Fin 10 → Prop}


variable {t : Deca}

variable {X : Tag} {i j : Fin 10}

lemma Snag.single {a : Fin 10} (h : Snag t P)
    (k : ∀ i, X i = true ↔ i = a) (b : ¬Stalled (shadeTag X t)) :
    ∃ i, P a i ∧ i ≠ a := by
  obtain ⟨i,j,u,v,g⟩ := h.escape b
  obtain rfl := (k i).mp u
  exact ⟨j,g,fun q => Bool.false_ne_true (v.symm.trans ((k j).mpr q))⟩

/-- A single pivot. Connections to positions 1, 7 or 9 separate
    a useful complementary interval. Only the pair 3,5 remains. -/
lemma pass0202021213 : ¬Stalled (ten q0 q2 q0 q2 q0 q2 q1 q2 q1 q3) := by
  have x5 : ¬Stalled (shadeTag (ten false false false false false true false false false false) (ten q0 q2 q0 q2 q0 q2 q1 q2 q1 q3)) := by
    intro bad
    apply bad.obstruction
    refine ⟨q0,q1,q3,q2,q3,q2,?_⟩
    unfold Crown wedge
    decide
  have x6 : ¬Stalled (shadeTag (ten false false false false false false true false false false) (ten q0 q2 q0 q2 q0 q2 q1 q2 q1 q3)) := by
    intro bad
    apply bad.obstruction
    refine ⟨q0,q1,q3,q1,q3,q2,?_⟩
    unfold Crown wedge
    decide
  have x24 : ¬Stalled (shadeTag (ten false false true false true false false false false false) (ten q0 q2 q0 q2 q0 q2 q1 q2 q1 q3)) := by
    intro bad
    apply bad.obstruction
    refine ⟨q1,q3,q0,q3,q0,q2,?_⟩
    unfold Crown wedge
    decide
  have x35 : ¬Stalled (shadeTag (ten false false false true false true false false false false) (ten q0 q2 q0 q2 q0 q2 q1 q2 q1 q3)) := by
    intro bad
    apply bad.obstruction
    refine ⟨q0,q3,q1,q2,q3,q2,?_⟩
    unfold Crown wedge
    decide
  have x68 : ¬Stalled (shadeTag (ten false false false false false false true false true false) (ten q0 q2 q0 q2 q0 q2 q1 q2 q1 q3)) := by
    intro bad
    apply bad.obstruction
    refine ⟨q0,q1,q3,q1,q3,q2,?_⟩
    unfold Crown wedge
    decide
  intro stuck
  obtain ⟨P,h⟩ := stuck.snag
  have lone (j : Fin 10) (d : P 5 j) (w : j ≠ 5) : j = 3 := by
    have g : j = 1 ∨ j = 3 ∨ j = 7 ∨ j = 9 :=
      (show ∀ i, i ≠ 5 → ((ten q0 q2 q0 q2 q0 q2 q1 q2 q1 q3) i).1 = ((ten q0 q2 q0 q2 q0 q2 q1 q2 q1 q3) 5).1 →
        i = 1 ∨ i = 3 ∨ i = 7 ∨ i = 9 by decide) _ w (h.bit d).symm
    rcases g with rfl|rfl|rfl|rfl
    · exact (x24 (h.halt (h.disk.eqv.symm d) (funext (by decide)))).elim
    · rfl
    · exact (x6 (h.halt d (funext (by decide)))).elim
    · exact (x68 (h.halt d (funext (by decide)))).elim
  obtain ⟨k,p,g⟩ := h.single (a:=5) (by decide) x5
  obtain rfl := lone k p g
  apply x35
  apply h.trap
  intro i j v y
  have w : P 5 i := by
    rcases (show ∀ k : Fin 10, (ten false false false true false true false false false false) k = true → k = 3 ∨ k = 5 by decide) i y with rfl|rfl
    · exact p
    exact h.disk.eqv.refl _
  by_cases s : j = 5
  · subst j; rfl
  obtain rfl := lone j (h.disk.eqv.trans w v) s
  rfl

lemma pass0101213132 : ¬Stalled (ten q0 q1 q0 q1 q2 q1 q3 q1 q3 q2) := by
  have x0123 : ¬Stalled (shadeTag (ten true true true true false false false false false false) (ten q0 q1 q0 q1 q2 q1 q3 q1 q3 q2)) := by
    intro bad
    apply bad.obstruction
    refine ⟨q1,q2,q3,q0,q2,q0,?_⟩
    unfold Crown wedge
    decide
  have x4 : ¬Stalled (shadeTag (ten false false false false true false false false false false) (ten q0 q1 q0 q1 q2 q1 q3 q1 q3 q2)) := by
    intro bad
    have v := bad.turn.turn.turn.turn.reverse.renamed
      (perm6 q1 q2 q3 q0 (palette q3 q0 q1 q2) ⟨rfl,rfl,rfl,rfl⟩)
    apply pass0202021213
    exact v.change_ten (ten_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have x5 : ¬Stalled (shadeTag (ten false false false false false true false false false false) (ten q0 q1 q0 q1 q2 q1 q3 q1 q3 q2)) := by
    intro bad
    apply bad.obstruction
    refine ⟨q0,q2,q3,q1,q2,q1,?_⟩
    unfold Crown wedge
    decide
  exact pivot_run (by decide) x4 x0123 x5

end Frontier

end Xinghan.Plane
