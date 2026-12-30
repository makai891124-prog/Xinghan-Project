import RimProbeDoubleHoles

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {b : Bool} {w : I → Hue} {s : Bool → ℤ}
variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T : Tables V} {f : V → Hue}

variable {a d m : I} {L : I → Prop} {p : I → Bool}

/-- A block met strictly between two visits to another block cannot get outside. -/
theorem caught_inside (z : DiskOrder P) (l : i < j) (r : j < k) (e : P i k)
    (b : ¬ P i j) (t : P j m) : i < m ∧ m < k := by
  have v : ¬ P i m := fun f => b (z.eqv.trans f (z.eqv.symm t))
  constructor
  · rcases lt_trichotomy m i with h|h|h
    · exact (v (z.eqv.symm (z.flat h l r (z.eqv.symm t) e))).elim
    · exact (v (h.symm ▸ z.eqv.refl i)).elim
    exact h
  rcases lt_trichotomy m k with h|h|h
  · exact h
  · exact (v (h.symm ▸ e)).elim
  exact (b (z.flat l r h e t)).elim

def awayFrom (P : I → I → Prop) (a d x : I) : Prop := ¬ P x a ∧ ¬ P x d

theorem internal_class (z : DiskOrder P) (lo : ∀ w, a ≤ w) (hi : ∀ w, w ≤ d)
    (l : i < j) (r : j < k) (b : ¬ P i j) (c : ¬ P j k) :
    ∃ x, awayFrom P a d x := by
  by_contra no
  have v (x) : P x a ∨ P x d := or_iff_not_imp_left.mpr fun h =>
    Classical.byContradiction fun g => no ⟨x,h,g⟩
  have t : P i k := by
    rcases v i with x|x <;> rcases v j with y|y <;> rcases v k with w|w <;>
      first | exact z.eqv.trans x (z.eqv.symm w)
            | exact (b (z.eqv.trans x (z.eqv.symm y))).elim
            | exact (c (z.eqv.trans y (z.eqv.symm w))).elim
  rcases v j with y|y
  · exact (not_lt_of_ge (lo i)) (caught_inside z l r t b y).1
  exact (not_lt_of_ge (hi k)) (caught_inside z l r t b y).2

end Frontier

end Xinghan.Plane
