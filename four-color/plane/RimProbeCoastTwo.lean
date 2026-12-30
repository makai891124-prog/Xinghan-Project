import RimProbeCoastShared

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}

theorem sharedLand.twice (z : MaximalNet R S) (t : a ∈ U)
    (r : w ∈ landing R S U) (n : w ∉ sharedLand R S U) (e : R a w)
    (v₁ : v ∈ U) (v₂ : R a v) :
    2 ≤ (sharedLand R S U).card := by
  let K := insert a (landing R S (U.erase a))
  have u : v ∈ U.erase a := Finset.mem_erase.mpr ⟨(z.simple.diff _ _ v₂).symm,v₁⟩
  have m : v ∉ K := by
    intro l
    rcases Finset.mem_insert.mp l with h|h
    · exact z.simple.diff _ _ v₂ h.symm
    exact (landing.mem.mp h).2.1 u
  have q : w ∉ U.erase a := fun j => (landing.mem.mp r).2.1 (Finset.mem_erase.mp j).2
  obtain ⟨p,g⟩ := z.fan (z.names _ _ e).1 rfl
  have j (y : V) : ∃ i ∈ sharedLand R S U, i ≠ y := by
    obtain ⟨i,d,b,c⟩ := g.hit z.simple (sharedLand.split z.toCriticalNet U a)
      v₂ e u q m (sharedLand.not_hit z.toCriticalNet t r n e) y
    have l := (Finset.mem_insert.mp d).resolve_left (z.simple.diff _ _ b).symm
    obtain ⟨k,x,h,s,α⟩ := landing.mem.mp l
    obtain ⟨a₁,a₂⟩ := Finset.mem_erase.mp s
    have w : i ∈ landing R S U := landing.mem.mpr
      ⟨k,fun m => x (Finset.mem_erase.mpr ⟨(z.simple.diff _ _ b).symm,m⟩),h,a₂,α⟩
    exact ⟨_,sharedLand.two w a₂ t a₁ α (z.simple.back _ _ b),c⟩
  obtain ⟨i,h,_⟩ := j a
  obtain ⟨k,m,b⟩ := j i
  exact Finset.one_lt_card.mpr ⟨k,m,i,h,b⟩
end Frontier

end Xinghan.Plane
