import RimProbeBoxCorrespond

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I W K : Type} [CommRing K] [IsDomain K]
variable {s : I → I} {E : Finset (V × V)} {p : I → Fin 5 → V}
variable {D : Finset (W × W)} {b : Hue ≃ K}
variable {g : V ≃ W}

lemma arcPorts.single (R : V → V → Prop) (S : Finset V) : singleWall (arcPorts R S) :=
  fun _ u v => (arcPorts.mem.mp u).2.not_ge (arcPorts.mem.mp v).2.le

lemma arcPorts.exact {R : V → V → Prop} (z : Neighbours R) (S : Finset V) (u v : S) :
    fromEdge (arcPorts R S) u v ↔ R u v := by
  constructor
  · rintro (d|d)
    · exact (arcPorts.mem.mp d).1
    exact z.back _ _ (arcPorts.mem.mp d).1
  intro d
  exact arcPorts.covers z (e:=(u,v)) (recordDots.mem.mpr d)

variable [Fintype V]

def allNames (V : Type) [Fintype V] : V ≃ ↥(Finset.univ : Finset V) where
  toFun v := ⟨v,Finset.mem_univ v⟩
  invFun v := v.val
  left_inv _ := rfl
  right_inv _ := rfl

theorem singleWall.normalize (a : singleWall E) (l : Neighbours (fromEdge E)) :
    wallMap E (arcPorts (fromEdge E) Finset.univ) (allNames V) :=
  ⟨a,arcPorts.single _ _,fun u v => (arcPorts.exact l _ (allNames V u) (allNames V v)).symm⟩
end Frontier

end Xinghan.Plane
