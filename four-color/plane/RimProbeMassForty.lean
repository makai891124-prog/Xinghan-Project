import RimProbeMassTiny

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable {j : Fin 5} {c d : Bool}


variable {U W J : Finset V}

variable {l r₀ : Hue}

variable {γ δ η : Fin 5 → Bool}

theorem FiveViews.large_side (h : FiveViews E p y T)
    (d : twoDirections (viewMass T p y)) (m : evenRead (viewMass T p y))
    (i j : Fin 5) (c e : Bool) (u : twinMass (viewMass T p y) i j c e = 4) :
    32 ≤ ((labelsOn T p 0).card:ℤ) := by
  obtain ⟨β,a⟩ := m.tiny u
  rw [h.total]
  exact d.large m a

variable [Fintype V]

theorem FullFan.forty (h : FullFan R x p) (z : MaximalNet R S)
    (m : (friends R S (p s)).card = 6) :
    3840 ≤ (holes R x).card := by
  obtain ⟨q,k⟩ := h.all_joints z
  have e := h.even_labels z.toCriticalNet k
  have d := h.directions z.toCriticalNet k
  have l := h.joint_views z.toCriticalNet k
  have a := h.spot_total z.toCriticalNet
  have b := h.six_gap z k (i:=s-1) (by rwa [sub_add_cancel])
  dsimp only at b
  have t := l.twin_balance (s-1) (s-1+1) false true
  have r := l.twin_balance (s-1) (s-1+1) false false
  rw [ite_eq_right (by decide : false ≠ true)] at t
  rw [ite_eq_left rfl] at r
  by_contra! n
  have c : twinMass (viewMass (holes R x) p (afterJoint q)) (s-1) (s-1+1) false true = 4 ∨
      twinMass (viewMass (holes R x) p (afterJoint q)) (s-1) (s-1+1) false false = 4 := by omega
  rcases c with c|c <;> have q := l.large_side d e _ _ _ _ c <;> omega

end Frontier

end Xinghan.Plane
