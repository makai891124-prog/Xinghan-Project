import RimProbeSideArrow

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {R : V → V → Prop} {x y v : V} {S : Finset V}
variable {p q : Fin 5 → V} {f : V → Hue}

structure FiveDuo (R : V → V → Prop) (S : Finset V) (x : V) (p q : Fin 5 → V) : Prop where
  graph : MaximalNet R S
  fan : FullFan R x p
  off : ∀ i, outerVertex R x p i (q i)
  middle : (friends R S (p 1)).card = 5

def duoSix (p q : Fin 5 → V) := six (p 4) (p 3) (p 2) (q 2) (q 1) (p 0)

def duoSet (x : V) (p : Fin 5 → V) : Finset V := {x,p 1}

lemma in_duo : y ∈ duoSet x p ↔ y = x ∨ y = p 1 := by
  simp only [duoSet,Finset.mem_insert,Finset.mem_singleton]

theorem FiveDuo.joined (h : FiveDuo R S x p q) :
    JoinedCore R x (duoSet x p) := by
  have l : x ∈ duoSet x p := in_duo.mpr (.inl rfl)
  refine ⟨l,?_⟩
  intro w u
  rcases in_duo.mp u with rfl|rfl
  · exact connect_refl _
  exact connect_of_rel ⟨h.fan.spoke _,l,u⟩

theorem FiveDuo.unique [Fintype V] (h : FiveDuo R S x p q) :
    Injective (duoSix p q) := by
  let i : Fin 6 → (Fin 5 ⊕ Fin 5) := six (.inl 4) (.inl 3) (.inl 2) (.inr 2) (.inr 1) (.inl 0)
  have inj : ∀ s t, i s = i t → s = t := by unfold i; decide
  have d : Injective (Sum.elim p q) := by
    rintro (a|a) (b|b) t
    · exact congrArg Sum.inl (h.fan.inj t)
    · exact ((h.off b).separate h.fan (by decide) h.graph.toCriticalNet a t.symm).elim
    · exact ((h.off a).separate h.fan (by decide) h.graph.toCriticalNet b t).elim
    exact congrArg Sum.inr ((outer_injective h.fan (by decide) h.graph h.off) t)
  have r : duoSix p q = Sum.elim p q ∘ i := six_ext rfl rfl rfl rfl rfl rfl
  rw [r]
  exact d.comp (fun s t => inj s t)

end Frontier

end Xinghan.Plane
