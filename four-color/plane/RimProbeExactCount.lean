import RimProbeExactEuler

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical
variable {V D : Type} {G : Hypermap D} {k : D → V} {R : V → V → Prop}
variable {S : Finset V} {P : V → Bool}
variable [Fintype D]

theorem MaximalNet.dart_count [Fintype V] (z : MaximalNet R S) (h : Drawing G k R)
    (m : Economical G R) : Fintype.card D + 12 = 6 * S.card := by
  have n := node_bound z.simple h m z.names (fun a ha => by have := at_least_five z.toCriticalNet ha; omega)
  have l := z.small_nodes h m
  have u := face_bound z.simple h m z.names
  have v := all_faces z.toCriticalNet h
  have d := z.one_part h m
  have a := two_sides (simple_edge z.simple h m)
  rw [show Fintype.card (Side G) = fcard G.edge Set.univ from count_parts _] at a
  have e := G.evenGenus
  obtain ⟨x,b,_⟩ := critical_five z.toCriticalNet
  obtain ⟨w,t⟩ := Finset.card_pos.mp
    (lt_of_lt_of_le (by decide : 0 < 5) (at_least_five z.toCriticalNet b))
  obtain ⟨i,_⟩ := h.edge _ _ (friend_mem.mp t).2
  let _ : Fintype (Parts G.glink) := Fintype.ofFinite _
  have p : 0 < nComp G.glink Set.univ := by
    rw [←count_parts]
    exact Fintype.card_pos_iff.mpr ⟨block G.glink i⟩
  unfold EvenGenus eulerLhs eulerRhs at e
  rw [show G.genus = 0 from h.planar] at e
  omega

theorem face_neighbours (z : CriticalNet R S) (h : Drawing G k R)
    (m : Economical G R) (F : V → V → ℤ) :
    ∑ i, F (k (G.edge i)) (k i) = ∑ v ∈ S, ∑ w ∈ friends R S v, F w v := by
  rw [← Finset.sum_fiberwise_of_maps_to (g:=k) (t:=S)
    (fun i _ => label_in_set z.simple h m z.names i)]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_bij (fun i _ => k (G.edge i))
  · intro i e
    have a := all_live z.simple h m i
    rw [(Finset.mem_filter.mp e).2] at a
    exact friend_mem.mpr ⟨(z.names _ _ a).2,a⟩
  · intro i e j w l
    exact no_parallel z.simple h m
      ((Finset.mem_filter.mp e).2.trans (Finset.mem_filter.mp w).2.symm) l
  · intro w t
    obtain ⟨i,r,s⟩ := h.edge _ _ (friend_mem.mp t).2
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,r⟩,s⟩
  intro i t
  rw [(Finset.mem_filter.mp t).2]
end Frontier

end Xinghan.Plane
