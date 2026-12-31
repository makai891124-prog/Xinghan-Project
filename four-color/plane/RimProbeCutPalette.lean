import RimProbeCutJoint

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {t : ℕ}

variable [Fintype V] {A B C : Finset (V → Bool)}

def shadeSet (E : Finset (V × V)) (t : ℕ) :=
  Finset.univ.filter (maximalBits E t)

lemma shadeSet.mem : x ∈ shadeSet E t ↔ maximalBits E t x := by
  simp [shadeSet]

def splitHues : (V → Hue) ≃ ((V → Bool) × (V → Bool)) where
  toFun f := (fun a => (f a).1, fun a => (f a).2)
  invFun p := shadeHue p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem cutBound.joint (h : cutBound E t) (u : E.card = 3*t) :
    jointSize (shadeSet E t) (shadeSet E t) (shadeSet E t) = (legalPanel E).card := by
  let A := shadeSet E t
  have s : (legalPanel E).image splitHues =
      ((A ×ˢ A).filter fun p => shadeMix p.1 p.2 ∈ A) := by
    ext ⟨x,y⟩
    rw [Finset.mem_image,Finset.mem_filter,Finset.mem_product]
    simp only [A,shadeSet.mem]
    constructor
    · rintro ⟨a,d,g⟩
      have w : a = shadeHue x y := splitHues.injective g
      rw [w] at d
      exact and_assoc.mpr ((h.triple u x y).mp (legalPanel.mem.mp d))
    intro a
    exact ⟨shadeHue x y,legalPanel.mem.mpr ((h.triple u _ _).mpr (and_assoc.mp a)),rfl⟩
  exact (congrArg Finset.card s.symm).trans (Finset.card_image_of_injective _ splitHues.injective)
end Frontier

end Xinghan.Plane
