import RimProbeExactCount

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical
variable {V : Type} {R : V → V → Prop}
variable {S : Finset V} {P : V → Bool}

theorem MaximalNet.cut_edges [Fintype V] (z : MaximalNet R S) (d : faceCut R P) :
    edgeEnds (crossOnly R P) S + 8 = 4 * S.card := by
  obtain ⟨D,ft,G,k,h,m⟩ := cheapest z.drawn
  have v := z.dart_count h m
  have e := z.cut_count h m d
  rw [across_node h,face_neighbours z.toCriticalNet h m] at e
  have t : (edgeEnds (crossOnly R P) S : ℤ) = ∑ v ∈ S, ∑ w ∈ friends R S v, cuts P w v := by
    rw [edgeEnds,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro v _
    let f := fun v => (P v,false)
    change ((friends (crossOnly R (firstMap f)) S v).card:ℤ) = _
    rw [cross_ends]
    apply Finset.sum_congr rfl
    intro w _
    by_cases r : P v = P w
    · simp [cuts,r,f]
    simp [cuts,r,Ne.symm r,f]
  omega

end Frontier

end Xinghan.Plane
