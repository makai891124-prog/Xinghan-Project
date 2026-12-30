import RimProbeCoastSole

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}

def shorePairs (R : V → V → Prop) (S U : Finset V) :=
  ((landing R S U) ×ˢ U).filter fun e => R e.1 e.2

lemma shorePairs.mem : (v,w) ∈ shorePairs R S U ↔
    (v ∈ landing R S U ∧ w ∈ U) ∧ R v w := by
  simp only [shorePairs,Finset.mem_filter,Finset.mem_product]

theorem shorePairs.count : (shorePairs R S U).card = leavingEdges R S U := by
  have t (b : V) : ∑ w ∈ U, (if R b w then 1 else 0 : ℕ) = (friends R U b).card := by
    rw [Finset.sum_boole, Nat.cast_id]
    rfl
  have z := Finset.sum_product (landing R S U) U
    (fun e : V × V => if R e.1 e.2 then (1:ℕ) else 0)
  simp only [t] at z
  rw [Finset.sum_boole,Nat.cast_id] at z
  exact z

theorem shorePairs.unique (m : (v,w) ∈ shorePairs R S U) :
    (w,v) ∉ shorePairs R S U := by
  intro d
  exact (landing.mem.mp (shorePairs.mem.mp m).1.1).2.1 (shorePairs.mem.mp d).1.2

lemma landing.sole (z : CriticalNet R S) (m : a ∈ U) (l : U.card ≤ 1) :
    (friends R S a).card ≤ leavingEdges R S U := by
  have s : friends R S a ⊆ landing R S U := by
    intro v r
    obtain ⟨k,e⟩ := friend_mem.mp r
    exact landing.mem.mpr
      ⟨k,fun t => z.simple.diff _ _ e (Finset.card_le_one.mp l _ m _ t),a,m,z.simple.back _ _ e⟩
  exact (Finset.card_le_card s).trans
    ((Nat.le_add_right _ _).trans (sharedLand.cost R S U))
end Frontier

end Xinghan.Plane
