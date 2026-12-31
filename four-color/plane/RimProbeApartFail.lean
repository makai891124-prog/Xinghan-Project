import RimProbeApartTest

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}

variable {d₁ d₂ : S → Hue} {W : S → Prop} {F H B : Finset S}

variable {T : Prop} {P : S ⊕ S → Prop} {p₀ p₁ : S ⊕ S}

variable {v₀ : V} {p : Fin 5 → V} {a₁ b₁ c₁ d₃ : Fin 5}
variable {f g : ↥(S.erase v₀) → Hue}

/-- A local question on the deletion of two adjacent vertices.
    Neither of their colours has to be chosen in advance. -/
def sideRoom (R : V → V → Prop) (x y : V) :=
  ∃ f : V → Hue, (∀ i j, R i j → i ≠ x → i ≠ y → j ≠ x → j ≠ y → f i ≠ f j) ∧
    ∃ a b, a ≠ b ∧ ∀ j, R y j → j ≠ x → f j ≠ a ∧ f j ≠ b

lemma sideRoom.in_disk (y : ↥(S.erase v₀))
    (q : sideRoom R v₀ y) : twoRoom R y := by
  obtain ⟨d,k,a,b,c,h⟩ := q
  refine ⟨fun j => d j,_,_,c,?_,?_⟩
  · intro i j u v e
    exact k _ _ e (Finset.mem_erase.mp i.property).1 (fun w => u (Subtype.ext w))
      (Finset.mem_erase.mp j.property).1 (fun w => v (Subtype.ext w))
  intro j e
  exact h _ e (Finset.mem_erase.mp j.property).1

lemma twoRoom.out_disk (s : CoversNames R S) (y : ↥(S.erase v₀))
    (q : twoRoom R y) : sideRoom R v₀ y := by
  obtain ⟨z,a,b,c,k,q⟩ := q
  let d := fun i => if u : i ∈ S.erase v₀ then z ⟨i,u⟩ else q0
  have t (j : ↥(S.erase v₀)) : d j = z j := by
    simp only [d,dite_eq_left j.property]
  refine ⟨d,?_,_,_,c,?_⟩
  · intro i j e h r g w
    let i' : ↥(S.erase v₀) := ⟨i,Finset.mem_erase.mpr ⟨h,(s _ _ e).1⟩⟩
    let j' : ↥(S.erase v₀) := ⟨j,Finset.mem_erase.mpr ⟨g,(s _ _ e).2⟩⟩
    change d i' ≠ d j'
    rw [t,t]
    exact k _ _ (fun v => r (congrArg Subtype.val v)) (fun v => w (congrArg Subtype.val v)) e
  intro j e h
  let j' : ↥(S.erase v₀) := ⟨j,Finset.mem_erase.mpr ⟨h,(s _ _ e).2⟩⟩
  change d j' ≠ _ ∧ d j' ≠ _
  rw [t]
  exact q _ e

end Frontier

end Xinghan.Plane
