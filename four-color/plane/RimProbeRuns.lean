import RimProbeArc

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {f : V → Hue}
variable {u : Fin 10 → V} {P : Fin 10 → Fin 10 → Prop}


variable {t : Deca}

lemma Stalled.change_ten {s : Deca} (h : Stalled t) (g : t = s) : Stalled s := g ▸ h


lemma pass0102010212 : ¬Stalled (ten q0 q1 q0 q2 q0 q1 q0 q2 q1 q2) := by
  have x456 : ¬Stalled (shadeTag (ten false false false false true true true false false false) (ten q0 q1 q0 q2 q0 q1 q0 q2 q1 q2)) := by
    intro bad
    apply bad.obstruction
    refine ⟨q1,q2,q3,q2,q0,q3,?_⟩
    unfold Crown wedge
    decide
  have x7 : ¬Stalled (shadeTag (ten false false false false false false false true false false) (ten q0 q1 q0 q2 q0 q1 q0 q2 q1 q2)) := by
    intro bad
    apply bad.obstruction
    refine ⟨q0,q2,q1,q3,q2,q3,?_⟩
    unfold Crown wedge
    decide
  have x8 : ¬Stalled (shadeTag (ten false false false false false false false false true false) (ten q0 q1 q0 q2 q0 q1 q0 q2 q1 q2)) := by
    intro bad
    apply bad.obstruction
    refine ⟨q0,q2,q1,q2,q1,q3,?_⟩
    unfold Crown wedge
    decide
  exact pivot_run (by decide) x7 x456 x8

lemma pass0101021212 : ¬Stalled (ten q0 q1 q0 q1 q0 q2 q1 q2 q1 q2) := by
  have x9 : ¬Stalled (shadeTag (ten false false false false false false false false false true) (ten q0 q1 q0 q1 q0 q2 q1 q2 q1 q2)) := by
    intro bad
    apply bad.obstruction
    refine ⟨q1,q3,q2,q3,q0,q2,?_⟩
    unfold Crown wedge
    decide
  have x01234 : ¬Stalled (shadeTag (ten true true true true true false false false false false) (ten q0 q1 q0 q1 q0 q2 q1 q2 q1 q2)) := by
    intro bad
    apply bad.obstruction
    refine ⟨q1,q2,q3,q0,q3,q0,?_⟩
    unfold Crown wedge
    decide
  have x5 : ¬Stalled (shadeTag (ten false false false false false true false false false false) (ten q0 q1 q0 q1 q0 q2 q1 q2 q1 q2)) := by
    intro bad
    apply bad.obstruction
    refine ⟨q1,q2,q3,q2,q0,q3,?_⟩
    unfold Crown wedge
    decide
  exact pivot_run (by decide) x01234 x9 x5

end Frontier

end Xinghan.Plane
