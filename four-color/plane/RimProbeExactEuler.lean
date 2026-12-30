import RimProbeExactPart

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical
variable {V D : Type} {G : Hypermap D} {k : D → V} {R : V → V → Prop}
variable {S : Finset V} {P : V → Bool}
variable [Fintype D]

lemma all_faces (z : CriticalNet R S) (h : Drawing G k R) :
    S.card ≤ fcard G.face Set.univ := by
  have e (v : S) : ∃ i, k i = v.val := by
    obtain ⟨x,a⟩ := Finset.card_pos.mp
      (lt_of_lt_of_le (by decide : 0 < 5) (at_least_five z v.property))
    obtain ⟨i,b,_⟩ := h.edge _ _ (friend_mem.mp a).2
    exact ⟨i,b⟩
  choose c w using e
  let _ : Fintype (Parts (frel G.face)) := Fintype.ofFinite _
  have t : Injective (fun v : S => block (frel G.face) (c v)) := by
    intro a b u
    apply Subtype.ext
    rw [←w a,←w b]
    exact (h.region _ _).mpr ((block_eq (fconnect_sym G.faceI) _ _).mp u)
  rw [←show Fintype.card (Parts (frel G.face)) = fcard G.face Set.univ from count_parts _,←Fintype.card_coe]
  exact Fintype.card_le_of_injective _ t

theorem MaximalNet.small_nodes (z : MaximalNet R S) (h : Drawing G k R)
    (m : Economical G R) : Fintype.card D ≤ 3 * fcard G.node Set.univ := by
  let A := Parts (frel G.node)
  let _ : Fintype A := Fintype.ofFinite _
  let f := block (frel G.node)
  have size (p : A) (_ : p ∈ Finset.univ) :
      (Finset.univ.filter (fun i => f i = p)).card ≤ 3 := by
    obtain ⟨x,rfl⟩ := block_surj _ p
    have l : Finset.univ.filter (fun i => f i = f x) ⊆ {x,G.node x,G.node (G.node x)} := by
      intro i e
      have w := (block_eq (fconnect_sym G.nodeI) x i).mp (Finset.mem_filter.mp e).2.symm
      clear e
      induction w with
      | refl => simp
      | tail _ r ih =>
        simp only [Finset.mem_insert,Finset.mem_singleton] at *
        rw [←r]
        rcases ih with rfl|rfl|rfl <;> simp [z.node_three h m]
    refine (Finset.card_le_card l).trans ?_
    have t := Finset.card_insert_le x ({G.node x,G.node (G.node x)} : Finset D)
    have s := Finset.card_insert_le (G.node x) ({G.node (G.node x)} : Finset D)
    rw [Finset.card_singleton] at s
    omega
  have b := Finset.sum_le_sum size
  rw [Finset.sum_card_fiberwise_eq_card_filter,Finset.sum_const,smul_eq_mul,
    Finset.card_univ, mul_comm] at b
  rw [←show Fintype.card A = fcard G.node Set.univ from count_parts _]
  simpa [A] using b
end Frontier

end Xinghan.Plane
