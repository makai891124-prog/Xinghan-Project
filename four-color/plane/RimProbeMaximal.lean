import RimProbeAddEdge

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V D : Type} {G : Hypermap D} {k : D → V} {R Q : V → V → Prop} {x i j : D}

variable {n : G.node (G.node x) ≠ x} {r s : D ⊕ Bool}
variable {S : Finset V} {a b c : V}

structure MaximalNet (R : V → V → Prop) (S : Finset V) : Prop extends CriticalNet R S where
  closed : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Drawn (withEdge R a b) → R a b

lemma enlarge_net (z : CriticalNet R S) (e : a ∈ S) (f : b ∈ S) (d : a ≠ b)
    (h : Drawn (withEdge R a b)) : CriticalNet (withEdge R a b) S := by
  refine ⟨withEdge_back z.simple d,h,withEdge_names z.names e f,?_,z.smaller⟩
  rintro ⟨g,q⟩
  exact z.failure ⟨g,fun i j r => q _ _ (.inl r)⟩

section
variable [Fintype V]

theorem maximal_net (z : CriticalNet R S) : ∃ Q, MaximalNet Q S := by
  let E := (Finset.univ.filter (fun Q => CriticalNet Q S)).filter (fun Q => ∀ i j, R i j → Q i j)
  have first : R ∈ E := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩,fun _ _ e => e⟩
  obtain ⟨Q,r,best⟩ := Finset.exists_max_image E (fun Q => (allEdges Q).card) ⟨R,first⟩
  have q := (Finset.mem_filter.mp r).2
  have h := (Finset.mem_filter.mp (Finset.mem_filter.mp r).1).2
  refine ⟨Q,h,?_⟩
  intro a e b f d t
  by_contra n
  have m : withEdge Q a b ∈ E :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,enlarge_net h e f d t⟩,fun i j k => .inl (q _ _ k)⟩
  have p : allEdges Q ⊂ allEdges (withEdge Q a b) := by
    constructor
    · intro v u
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inl (Finset.mem_filter.mp u).2⟩
    intro g
    have v : (a,b) ∈ allEdges (withEdge Q a b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inr (.inl ⟨rfl,rfl⟩)⟩
    exact n (Finset.mem_filter.mp (g v)).2
  exact not_le.mpr (Finset.card_lt_card p) (best _ m)

end

variable [Fintype D]

theorem MaximalNet.corner (z : MaximalNet R S) (h : Drawing G k R) (m : Economical G R)
    (x : D) : R (k (G.edge x)) (k (G.node x)) := by
  obtain ⟨d,n⟩ := corner_clean z.toCriticalNet h m x
  exact z.closed _ (label_in_set z.simple h m z.names _) _
    (label_in_set z.simple h m z.names _) d (add_corner h n)

theorem MaximalNet.consecutive (z : MaximalNet R S) (h : Drawing G k R)
    (m : Economical G R) (x : D) : R (k (G.edge x)) (k (G.edge (G.face x))) := by
  have q := z.corner h m (G.face x)
  have u := G.edgeK (G.edge x)
  rw [h.flip] at u
  rw [u] at q
  exact z.simple.back _ _ q

end Frontier

end Xinghan.Plane
