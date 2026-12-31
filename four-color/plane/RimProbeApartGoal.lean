import RimProbeApartReduce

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

open Canopy

/-- This is a strengthening to test. Only one successful oriented edge is
    needed. No four-colour conclusion or minimal failure occurs in the input. -/
def SideRoomGoal : Prop :=
  ∀ {V : Type} [Fintype V] (R : V → V → Prop) (S : Finset V),
    fanFrame R S → robustFive R S →
    (∀ (p : Fin 5 → V) (U : Finset V), FiveBand R p → U ⊆ S \ pentSet p →
      fence R U (pentSet p) → 2 ≤ U.card → 2 ≤ (S \ (U ∪ pentSet p)).card → False) →
    ∃ x y : V, ∃ p : Fin 5 → V, FullFan R x p ∧ R x y ∧ sideRoom R x y

theorem signs_of_side_room (h : SideRoomGoal) : SignGoal := by
  apply signs_of_remaining
  intro V _ R S z _ _ _
  have r : robustFive R S := fun _ a b => z.five_connected a b
  obtain ⟨_,_,_,f,e,q⟩ := h R S (fanFrame.of_maximal z) r
    (fun _ _ l a b c d => z.pentagon l a b c d)
  exact f.no_room z.toCriticalNet e q

theorem real_plane_of_side_room (h : SideRoomGoal) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_signs (signs_of_side_room h)

end Frontier

end Xinghan.Plane
