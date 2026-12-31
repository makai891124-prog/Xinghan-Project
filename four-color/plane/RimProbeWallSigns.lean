import RimProbeWallStar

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


theorem five_wall_iff : FiveWallGoal ↔ SignGoal := by
  constructor
  · intro h
    apply signs_of_remaining
    intro V _ R S z m _ _
    obtain ⟨a,p⟩ := Finset.card_pos.mp (show 0 < (selected R S).card by omega)
    have q : a ∈ degreeFive R S := (Finset.mem_filter.mp p).2.1
    obtain ⟨d,k⟩ := Finset.mem_filter.mp q
    let u : S := ⟨a,d⟩
    have w := h R S z.simple z.drawn z.names z.port_size u k
    exact z.failure ((arcPorts.wall_test (u:=u) z.simple z.drawn z.names z.port_size k).mp w)
  intro p V _ R S g h s d u a
  exact (arcPorts.wall_test g h s d a).mpr (colours_of_signs p g h)

theorem real_plane_of_five_walls (h : FiveWallGoal) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_signs (five_wall_iff.mp h)

end Frontier

end Xinghan.Plane
