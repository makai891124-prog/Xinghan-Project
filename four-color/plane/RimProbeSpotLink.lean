import RimProbeSpotCircle

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

def afterJoint (q : Fin 5 → V) (i : Fin 5) := q (i+1)

variable [Fintype V]

theorem FullFan.joint_views (h : FullFan R x p) (z : CriticalNet R S)
    (g : ∀ i, JointAt p R x i (q i)) :
    FiveViews (allEdges (omitAt R x)) p (afterJoint q) (holes R x) :=
  h.closed_views z.simple z.drawn z.names (fun i => ⟨joint_next g i,
    (g (i+1)).1.2,(g (i+1)).2⟩) z.failure

theorem ExtraAt.weight (e : ExtraAt R x p q (i+1) v)
    (h : FullFan R x p) (z : MaximalNet R S)
    (g : ∀ k, JointAt p R x k (q k)) (m : (friends R S (p (i+1))).card = 6) :
    bitDistance (viewMass (holes R x) p (afterJoint q)) i (i+1) =
      weightAt (roundSix x p q (i+1) v) (holes R (p (i+1))) nestCode := by
  let U := roundSix x p q (i+1) v
  have f : FullFan R (p (i+1)) U := e.six_fan h z g m
  have l := z.toCriticalNet
  have r := h.rotate_five (i-1)
  have u : ringShift p (i-1) 1 = p i := by rw [ringShift,sub_add_cancel]
  have w : ringShift p (i-1) 2 = p (i+1) := by
    rw [ringShift,(by decide : ∀ j : Fin 5, j-1+2=j+1) i]
  have j : ringShift p (i-1) 3 = p (i+2) := by
    rw [ringShift,(by decide : ∀ j : Fin 5, j-1+3=j+2) i]
  have a : U 1 = ringShift p (i-1) 1 := by
    change p (i+1-1) = _
    rw [u,add_sub_cancel_right]
  have b : U 5 = ringShift p (i-1) 3 := by
    change p (i+1+1) = _
    rw [j,add_assoc];rfl
  have k := r.nested_measure l (u:=U) (w.symm ▸ f) rfl a b
  rw [u,j,w] at k
  have t := (h.joint_views l g).tag_weight i
  have z₀ := t.symm.trans k
  exact mul_left_cancel₀ (by decide : (24 : ℤ) ≠ 0) z₀

end Frontier

end Xinghan.Plane
