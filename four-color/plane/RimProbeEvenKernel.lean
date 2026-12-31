import RimProbeEvenForm

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {E : Finset (V × V)} {S : Finset V} {R : V → V → Prop}
variable {m : V → ℕ} {x y : V → Bool} {f : V → Hue}

variable {a b c d i j : V} {L : V → V → Prop}

variable {e : S × S} {r w : S → Bool} {u v : S}

variable {P Q : V → Prop}


def EvenRegionGoal : Prop :=
  ∀ {V : Type} [Fintype V] (R : V → V → Prop) (S : Finset V),
    Neighbours R → Drawn R → CoversNames R S →
    (arcPorts R S).card + 6 = 3 * Fintype.card ↥S →
      (cleanCuts (arcPorts R S) (S.card-2)).Nonempty

theorem arcPorts.clean_test (g : Neighbours R) (h : Drawn R) (s : CoversNames R S)
    (d : (arcPorts R S).card + 6 = 3 * Fintype.card ↥S) :
    (cleanCuts (arcPorts R S) (S.card-2)).Nonempty ↔ CanUse R Quad := by
  rw [←arcPorts.palette g s]
  constructor
  · rintro ⟨x,u⟩
    obtain ⟨w,p⟩ := (arcPorts.clean g h s d x).mp u
    exact ⟨_,legalPanel.mem.mpr p⟩
  rintro ⟨f,u⟩
  exact ⟨fun i => (f i).1,(arcPorts.clean g h s d _).mpr
    ⟨fun i => (f i).2,legalPanel.mem.mp u⟩⟩

theorem even_region_iff : EvenRegionGoal ↔ SignGoal := by
  constructor
  · intro k
    apply signs_of_remaining
    intro V _ R S z _ _ _
    exact z.failure ((arcPorts.clean_test z.simple z.drawn z.names z.port_size).mp
      (k R S z.simple z.drawn z.names z.port_size))
  intro k V _ R S g h s d
  exact (arcPorts.clean_test g h s d).mpr (colours_of_signs k g h)

theorem real_plane_of_even_regions (k : EvenRegionGoal) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_signs (even_region_iff.mp k)

end Frontier

end Xinghan.Plane
