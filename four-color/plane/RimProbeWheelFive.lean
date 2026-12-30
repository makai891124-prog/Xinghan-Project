import RimProbeWheelClock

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

theorem MaximalNet.wheel_count (z : MaximalNet R S)
    (k : a ∈ S) (e : a ≠ x) (u : ¬R x a)
    (q : quarterBeat B a N) (r : markRun R x B) (g : recursTwenty x B) :
    5 ≤ (friends R S a).card ∧ (friends R S a).card ≤ transferCount R x S B := by
  have l := at_least_five z.toCriticalNet k
  let d := (friends R S a).card
  let _ : NeZero d := ⟨by dsimp [d]; omega⟩
  obtain ⟨v,h⟩ := z.fan k (show (friends R S a).card = d from rfl)
  have o (i : Fin d) : v i ≠ x :=
    fun t => u (t ▸ z.simple.back _ _ (h.spoke i))
  exact ⟨l,h.wheel_degree (by dsimp [d]; omega) e o q r g z.toCriticalNet⟩

variable [Fintype V]

theorem FullFan.five_passes
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (b : dialRun (holes R x) p (afterJoint q) x β B) :
    ∃ a, insideTwo R x p a ∧ 5 ≤ (friends R S a).card ∧
      (friends R S a).card ≤ transferCount R x S B := by
  obtain ⟨n,a,_,v,w,t⟩ := h.star_transfer z k c d b
  have u : ¬R x a := by
    intro y
    obtain ⟨i,l⟩ := h.full _ y
    exact v.2.1 i l.symm
  obtain ⟨N,Q⟩ := w.quarters
  exact ⟨a,v,z.wheel_count (t.first _ (t.root 0)) v.1 u Q b.mark_run (h.twenty z k d b)⟩
end Frontier

end Xinghan.Plane
