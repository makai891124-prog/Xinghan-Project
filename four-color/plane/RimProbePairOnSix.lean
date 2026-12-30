import RimProbeOuterBridge

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {R : V → V → Prop} {x y : V} {S : Finset V}
variable {p q : Fin 6 → V} {f : V → Hue}

structure PairOnSix (R : V → V → Prop) (S : Finset V) (x : V) (p q : Fin 6 → V) : Prop where
  graph : MaximalNet R S
  fan : FullFan R x p
  off : ∀ i, outerVertex R x p i (q i)
  left : (friends R S (p 4)).card = 5
  right : (friends R S (p 5)).card = 5

def sevenAround (p q : Fin 6 → V) := seven (p 3) (q 4) (q 5) (q 0) (p 0) (p 1) (p 2)

def coreThree (x : V) (p : Fin 6 → V) : Finset V := {x,p 4,p 5}

lemma in_three : y ∈ coreThree x p ↔ y = x ∨ y = p 4 ∨ y = p 5 := by
  simp only [coreThree,Finset.mem_insert,Finset.mem_singleton]

theorem PairOnSix.joined (h : PairOnSix R S x p q) :
    JoinedCore R x (coreThree x p) := by
  have l : x ∈ coreThree x p := in_three.mpr (.inl rfl)
  refine ⟨l,?_⟩
  intro v u
  rcases in_three.mp u with rfl|rfl|rfl
  · exact connect_refl _
  · exact connect_of_rel ⟨h.fan.spoke _,l,u⟩
  exact connect_of_rel ⟨h.fan.spoke _,l,u⟩

theorem PairOnSix.unique [Fintype V] (h : PairOnSix R S x p q) :
    Injective (sevenAround p q) := by
  let i : Fin 7 → (Fin 6 ⊕ Fin 6) := seven (.inl 3) (.inr 4) (.inr 5) (.inr 0)
    (.inl 0) (.inl 1) (.inl 2)
  have inj : ∀ s t, i s = i t → s = t := by unfold i; decide
  have d : Injective (Sum.elim p q) := by
    rintro (a|a) (b|b) t
    · exact congrArg Sum.inl (h.fan.inj t)
    · exact ((h.off b).separate h.fan (by decide) h.graph.toCriticalNet a t.symm).elim
    · exact ((h.off a).separate h.fan (by decide) h.graph.toCriticalNet b t).elim
    exact congrArg Sum.inr ((outer_injective h.fan (by decide) h.graph h.off) t)
  have r : sevenAround p q = Sum.elim p q ∘ i := seven_ext rfl rfl rfl rfl rfl rfl rfl
  rw [r]
  exact d.comp (fun s t => inj s t)

end Frontier

end Xinghan.Plane
