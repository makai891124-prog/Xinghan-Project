import RimProbeTreeSum

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}


variable {t : Time} {U₀ : V → Stamp} {Q H : ℕ → V → Hue}
variable {N m j : ℕ} {i : Fin 5}

variable {E : V → V → Prop} {F : V → Prop} {A D : Finset V}
variable {P : V × V → Prop}


variable [Fintype V]

theorem FullFan.seven_passes

    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) :
    7 ≤ transferCount R x S B := by
  obtain ⟨n,a,_,w,r,v,_⟩ := h.twelve_moves z k c d b
  have o := h.pass_sum z k c d b r w.1
  unfold stepMass at o
  omega

theorem FullFan.pass_limits

    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) :
    ∃ n a, (n = 0 ∨ n = 5) ∧ insideTwo R x p a ∧ rotorAt (fromTick B n) a ∧
      let t := transferCount R x S B
      ((friends R S a).card = 6 → 11 ≤ t) ∧
      (7 ≤ (friends R S a).card → 8 ≤ t) ∧
      ((friends R S a).card = 5 → (∀ v, R a v → (friends R S v).card ≤ 7) → 9 ≤ t) ∧
      (t ≤ 7 → (friends R S a).card = 5 ∧ ∃ b c, R a b ∧ R a c ∧ b ≠ c ∧
        8 ≤ (friends R S b).card ∧ 8 ≤ (friends R S c).card) := by
  obtain ⟨n,a,y,w,r,v,o,l,t⟩ := h.transfer_limits z k c d b
  have s := h.pass_sum z k c d b r w.1
  refine ⟨n,a,y,w,r,?_,?_,?_,?_⟩
  · intro e
    have x := (v e).1
    omega
  · intro e
    have x := o e
    omega
  · intro e g
    have x := l e g
    omega
  intro e
  apply t
  omega
end Frontier

end Xinghan.Plane
