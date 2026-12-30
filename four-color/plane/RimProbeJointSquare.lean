import RimProbeJointFlow

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {F G : V → Bool} {L : V → ℤ} {A : Fin 5 → V → Bool}

def cutRimA (j : Fin 5) : Bool := decide (j = 2 ∨ j = 3)
def cutRimB (j : Fin 5) : Bool := decide (j = 3 ∨ j = 4)

lemma cut_values (h : Injective p) (i : Fin 5) :
    cutPotential p (p i) =
      (if i = 1 then 2 else if i = 2 then 4 else if i = 3 then 6 else if i = 4 then -2 else 0) := by
  unfold cutPotential
  split_ifs <;> simp_all only [h.eq_iff] <;> contradiction

lemma cut_on_rim (h : Injective p) (q : ∀ j, p j ≠ x)
    (l : ∀ j, F (p j) = cutRimA j) (r : ∀ j, G (p j) = cutRimB j) (i : Fin 5) :
    cutFlow F G x (cutPotential p) (p i) (p (i+1)) = 2 := by
  rw [cutFlow,ite_eq_right (not_or_intro (q _) (q _)),cut_values h,cut_values h]
  simp only [cutTurn,l,r]
  match i with
  | 0 | 1 | 2 | 3 | 4 => decide

theorem FullFan.square_turn (h : FullFan R x p) (z : MaximalNet R S)
    (l : ∀ j, F (p j) = cutRimA j) (r : ∀ j, G (p j) = cutRimB j)
    (w : ∀ a b, omitAt R x a b → apartFields F G a b) : False := by
  refine h.odd_line z (cutFlow.skew F G x (cutPotential p)) ?_ ?_ ?_
  · exact fun _ _ _ i j k => cutFlow.face i.1 j.1 k.1 (w _ _ i) (w _ _ j) (w _ _ k)
  · exact fun i => .inl (cut_on_rim h.inj (no_apex_on_rim z.simple h.toApexRim) l r i)
  exact fun a => by simp [cutFlow]
end Frontier

end Xinghan.Plane
