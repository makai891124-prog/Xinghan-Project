import RimProbeMaximal

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V D : Type} {G : Hypermap D} {k : D → V} {R Q : V → V → Prop} {x i j : D}

variable {n : G.node (G.node x) ≠ x} {r s : D ⊕ Bool}
variable {S : Finset V} {a b c : V}

variable [Fintype D]

lemma no_double_face (z : CriticalNet R S) (h : Drawing G k R)
    (i : D) (hx : k i ∈ S) : G.face (G.face i) ≠ i := by
  intro w
  have ring {v : D} (e : G.cface i v) : v = i ∨ v = G.face i := by
    induction e with
    | refl => exact .inl rfl
    | tail _ t ih =>
      rw [←t]
      rcases ih with rfl|rfl
      · exact .inr rfl
      · exact .inl w
  have sub : friends R S (k i) ⊆ {k (G.edge i),k (G.edge (G.face i))} := by
    intro j v
    obtain ⟨r,p,d⟩ := h.edge _ _ (friend_mem.mp v).2
    rw [←d]
    rcases ring ((h.region _ _).mp p.symm) with rfl|rfl <;> simp
  have b : (friends R S (k i)).card ≤ 2 :=
    (Finset.card_le_card sub).trans (by
      simpa using Finset.card_insert_le (k (G.edge i)) {k (G.edge (G.face i))})
  have m := at_least_four z hx
  omega

lemma double_dart (z : MaximalNet R S) (h : Drawing G k R) (m : Economical G R)
    (i : D) :
    2 ≤ (friends R (friends R S (k i)) (k (G.edge i))).card := by
  let j := G.edge (G.node i)
  have q : G.face j = i := G.nodeK _
  have f : k (G.face i) = k i := drawing_face h i
  have l : k j = k i := return_label h _
  have t := all_live z.simple h m (G.face i)
  have y := all_live z.simple h m j
  rw [f] at t
  rw [l] at y
  have e := z.consecutive h m j
  rw [q] at e
  apply Finset.one_lt_card.mpr
  refine ⟨_,friend_mem.mpr ⟨friend_mem.mpr ⟨(z.names _ _ t).2,t⟩,z.consecutive h m i⟩,
    _,friend_mem.mpr ⟨friend_mem.mpr ⟨(z.names _ _ y).2,y⟩,z.simple.back _ _ e⟩,?_⟩
  intro eq
  have d := no_parallel z.simple h m (f.trans l.symm) eq
  exact no_double_face z.toCriticalNet h i (z.names _ _ t).1
    ((congrArg G.face d).trans q)

omit [Fintype D] in
theorem MaximalNet.common (z : MaximalNet R S) (e : R a b) :
    (friends R (friends R S a) b).card = 2 := by
  obtain ⟨D,ft,G,k,h,m⟩ := cheapest z.drawn
  obtain ⟨i,rfl,rfl⟩ := h.edge _ _ e
  exact le_antisymm (contact_bound z.toCriticalNet e) (double_dart z h m i)

end Frontier

end Xinghan.Plane
