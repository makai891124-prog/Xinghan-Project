import RimProbePipeCore

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

theorem near_every_iff : NearEveryGoal ↔ SignGoal := by
  constructor
  · intro a
    apply signs_of_remaining
    intro V _ R S z m _ _
    obtain ⟨D,ft,G,k,d,c⟩ := cheapest z.drawn
    have p : FlatPrint R S G k := ⟨z.simple,z.names,d,c⟩
    have n : 3 ≤ S.card := by
      have t : selected R S ⊆ S := Finset.filter_subset _ _
      exact le_trans (by omega : 3 ≤ (selected R S).card) (Finset.card_le_card t)
    have h := p.cubic n z.port_size
    exact p.excluded z.toCriticalNet h
      (a G p.no_bridge h (p.all_near h z.toCriticalNet))
  intro t E _ _ G d h _
  exact signed_cut_iff.mpr t G d h

theorem real_plane_of_near_every (t : NearEveryGoal) :
    ∀ m : RealPlane.Map, RealPlane.SimpleMap m → RealPlane.ColorableWith 4 m :=
  real_plane_of_signs (near_every_iff.mp t)

end Frontier

end Xinghan.Plane
