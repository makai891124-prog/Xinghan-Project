import RimProbeBalance

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical Spin
variable {V : Type} {R L : V → V → Prop} {a b c d x i j : V} {U S K W : Finset V}
variable {H J : Prop → Prop → Prop}
variable {u : Fin 4 → V} {f g : V → Hue}

def fourSlots {α : Type} (a b c d : α) : Fin 4 → α
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d

lemma four_ext {α : Type} {v w : Fin 4 → α} (a : v 0 = w 0) (b : v 1 = w 1)
    (c : v 2 = w 2) (d : v 3 = w 3) : v = w := by
  funext i
  match i with
  | 0 => exact a
  | 1 => exact b
  | 2 => exact c
  | 3 => exact d

def oppositeSlots := fourSlots q0 q2 q1 q3

lemma align_square (p : Kempe.Proper L f) (ab : L (u 0) (u 1)) (bc : L (u 1) (u 2))
    (cd : L (u 2) (u 3)) (da : L (u 3) (u 0))
    (ac : f (u 0) ≠ f (u 2)) (bd : f (u 1) ≠ f (u 3)) :
    ∃ g, Kempe.Proper L g ∧ g ∘ u = oppositeSlots := by
  let v := f ∘ u
  let label := fun x => if x = v 0 then q0 else if x = v 2 then q1 else
      if x = v 1 then q2 else q3
  have k : label (v 0) = q0 ∧ label (v 2) = q1 ∧ label (v 1) = q2 ∧ label (v 3) = q3 := by
    simp only [label,v,comp_apply,ite_true,ite_eq_right ac.symm,
      ite_eq_right (p ab).symm,ite_eq_right (p bc),ite_eq_right (p da),
      ite_eq_right (p cd).symm,ite_eq_right bd.symm]
    exact ⟨trivial,trivial,trivial,trivial⟩
  let σ := (perm6 _ _ _ _ label k).symm
  refine ⟨σ ∘ f,fun _ _ e => σ.injective.ne (p e),?_⟩
  apply four_ext
  · exact σ.eq_symm_apply.mp rfl
  · exact σ.eq_symm_apply.mp rfl
  · exact σ.eq_symm_apply.mp rfl
  · exact σ.eq_symm_apply.mp rfl

end Frontier

end Xinghan.Plane
