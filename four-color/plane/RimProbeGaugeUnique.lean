import RimProbeGaugeCell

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

variable {M : (Fin 5 → Bool) → ℤ}

variable [Fintype V]

theorem FullFan.cell_balance (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (t : (holes R x).card < 5760)
    (m : (friends R S (p (i+1))).card = 6) (c d : Bool) :
    let M := viewMass (holes R x) p (afterJoint q)
    8 ≤ twinMass M i (i+1) c d ∧ twinMass M i (i+1) c d < 16 := by
  let M := viewMass (holes R x) p (afterJoint q)
  have y : richWord M := h.at_least_twice z k
  have a := h.spot_total z.toCriticalNet
  have b := h.six_gap z k m
  dsimp only at b
  have r := (h.joint_views z.toCriticalNet k).twin_balance i (i+1)
  have u := r false true
  have v := r false false
  rw [ite_eq_right (by decide : false ≠ true)] at u
  rw [ite_eq_left rfl] at v
  have e := y.cell (i:=i) (j:=i+1) (c:=false) (d:=true) (by unfold M;omega)
  have f := y.cell (i:=i) (j:=i+1) (c:=false) (d:=false) (by unfold M;omega)
  unfold M at e f
  have l := r c d
  dsimp only
  split at l <;> omega

theorem FullFan.two_signs (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (t : (holes R x).card < 5760)
    (m : (friends R S (p i)).card = 6)
    (a : 0 < viewMass (holes R x) p (afterJoint q) β)
    (b : 0 < viewMass (holes R x) p (afterJoint q) γ)
    (l : γ (i-1) = β (i-1)) (r : γ i = β i) : β = γ := by
  have u := h.cell_balance z k t (i:=i-1) (by rwa [sub_add_cancel]) (β (i-1)) (β i)
  dsimp only at u
  rw [sub_add_cancel] at u
  by_contra n
  exact (not_lt_of_ge (richWord.share (h.at_least_twice z k) a b n l r)) u.2
end Frontier

end Xinghan.Plane
