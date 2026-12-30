import RimProbeBoxWall

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I W K : Type} [CommRing K] [IsDomain K]
variable {s : I → I} {E : Finset (V × V)} {p : I → Fin 5 → V}
variable {D : Finset (W × W)} {b : Hue ≃ K}
variable {g : V ≃ W}

structure wallMap (E : Finset (V × V)) (D : Finset (W × W)) (g : V ≃ W) : Prop where
  left : singleWall E
  right : singleWall D
  same : ∀ u v, fromEdge E u v ↔ fromEdge D (g u) (g v)

def nextPort (D : Finset (W × W)) (g : V ≃ W) (r : V × V) :=
  if (g r.1,g r.2) ∈ D then (g r.1,g r.2) else (g r.2,g r.1)

lemma wallMap.mem (h : wallMap E D g) (r) (t : r ∈ E) : nextPort D g r ∈ D := by
  unfold nextPort
  split
  · assumption
  next n => exact ((h.same _ _).mp (Or.inl t)).resolve_left n

lemma wallMap.back (h : wallMap E D g) (r) (t : r ∈ E) :
    nextPort E g.symm (nextPort D g r) = r := by
  rcases r with ⟨i,j⟩
  have n : (j,i) ∉ E := h.left _ t
  by_cases k : (g i,g j) ∈ D <;> simp [nextPort,k,t,n]

lemma wallMap.other (h : wallMap E D g) : wallMap D E g.symm :=
  ⟨h.right,h.left,fun i j => by simpa using (h.same (g.symm i) (g.symm j)).symm⟩

lemma wallMap.image (h : wallMap E D g) :
    E.image (nextPort D g) = D := by
  ext r
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k,t,rfl⟩
    exact h.mem k t
  intro u
  exact ⟨_,h.other.mem _ u,h.other.back _ u⟩

lemma wallMap.inj (h : wallMap E D g) :
    Set.InjOn (nextPort D g) ↑E :=
  fun _ t _ w x => (h.back _ t).symm.trans ((congrArg (nextPort E g.symm) x).trans (h.back _ w))

theorem wallMap.card (h : wallMap E D g) : D.card = E.card :=
  (congrArg Finset.card h.image.symm).trans (Finset.card_image_iff.mpr h.inj)
end Frontier

end Xinghan.Plane
