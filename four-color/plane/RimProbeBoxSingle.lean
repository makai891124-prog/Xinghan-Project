import RimProbeBoxPlanar

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I W K : Type} [CommRing K] [IsDomain K]
variable {s : I → I} {E : Finset (V × V)} {p : I → Fin 5 → V}
variable {D : Finset (W × W)} {b : Hue ≃ K}

def singleWall (E : Finset (V × V)) : Prop := ∀ e ∈ E, e.swap ∉ E

lemma beltBase.reverse [Fintype I] {e : Belt I × Belt I} {d : I × Fin 7}
    (u : readPeg e = some d) (t : e ∈ beltBase s) : e = beltEdge s d.1 d.2 := by
  obtain ⟨⟨a,k⟩,_,rfl⟩ := Finset.mem_image.mp t
  have y := (beltEdge.inverse s a k).symm.trans u
  rw [←Option.some.inj y]
  rfl

lemma beltBase.no_back [Fintype I] (n : ∀ i, s i ≠ i) (i : I) :
    ∀ k, (beltEdge s i k).swap ∉ beltBase s := by
  apply belt_slots
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro h
    have d := beltBase.reverse (d:=(i,6)) rfl h
    simp [beltEdge,northPeg,upperPeg,rightPeg,southPeg] at d
  · intro h
    have d := beltBase.reverse (d:=(i,2)) rfl h
    simp [beltEdge,upperPeg,leftPeg,rightPeg] at d
  · intro h
    have d := beltBase.reverse (d:=(i,4)) rfl h
    simp [beltEdge,leftPeg,rightPeg,(n i).symm] at d
  · intro h
    have d := beltBase.reverse (d:=(s i,1)) rfl h
    simp [beltEdge,upperPeg,leftPeg,rightPeg] at d
  · intro h
    have d := beltBase.reverse (d:=(s i,2)) rfl h
    simp [beltEdge,leftPeg,rightPeg,(n i).symm] at d
  · intro h
    have d := beltBase.reverse (d:=(i,0)) rfl h
    simp [beltEdge,northPeg,upperPeg,leftPeg,southPeg] at d
  intro h
  have d := beltBase.reverse (d:=(i,0)) rfl h
  simp [beltEdge,northPeg,upperPeg,rightPeg,southPeg] at d

theorem beltBase.single [Fintype I] (n : ∀ i, s i ≠ i) : singleWall (beltBase s) := by
  intro e t
  obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp t
  exact beltBase.no_back n i j
end Frontier

end Xinghan.Plane
