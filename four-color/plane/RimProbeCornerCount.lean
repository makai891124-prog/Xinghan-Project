import RimProbeCornerParts

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V D : Type} {G : Hypermap D} {k : D → V} {R Q : V → V → Prop} {x i j : D}

variable {n : G.node (G.node x) ≠ x} {r s : D ⊕ Bool}

variable [Fintype D]

lemma corner_old_node (n : G.node (G.node x) ≠ x) (v : D ⊕ Bool) :
    G.cnode (edgeBack x v) (edgeBack x ((cornerMap n).node v)) := by
  change G.cnode _ (edgeBack x (cornerN G x v))
  cases v with
  | inl i =>
    rw [cornerN]
    split
    · rename_i h
      subst i
      exact G.cnodeC.mp (fconnect1 G.node _)
    split
    · rename_i h
      change G.cnode i x
      rw [←h]
      exact fconnect1 _ _
    exact fconnect1 G.node _
  | inr b =>
    cases b
    · exact connect_trans (fconnect1 G.node x) (fconnect1 G.node _)
    · exact connect_refl _

omit [Fintype D] in
lemma corner_triangle (n : G.node (G.node x) ≠ x)
    (h : (cornerMap n).cnode (.inr true) r) :
    r = .inr true ∨ r = .inl x ∨ r = .inl (G.node x) := by
  have d : x ≠ G.node x := fun e => n (by rw [← e,← e])
  induction h with
  | refl => exact .inl rfl
  | @tail i j _ e ih =>
    rw [←e]
    change cornerN G x i = _ ∨ cornerN G x i = _ ∨ cornerN G x i = _
    rcases ih with rfl|rfl|rfl
    · exact .inr (.inl rfl)
    · right;right
      rw [cornerN,ite_eq_right d,ite_eq_right d.symm]
    · left
      rw [cornerN,ite_eq_left rfl]

lemma corner_nodes (n : G.node (G.node x) ≠ x) :
    fcard G.node Set.univ < fcard (cornerMap n).node Set.univ := by
  refine parts_more (p:=edgeBack x) (cornerMap n).cnode_sym G.cnode_sym ?_
    (fun i => ⟨.inl i,connect_refl _⟩) (u:=.inr true) (v:=.inr false) (connect_refl _) ?_
  · intro i j q
    induction q with
    | refl => exact connect_refl _
    | tail _ e h =>
      rw [←e]
      exact connect_trans h (corner_old_node n _)
  intro k
  rcases corner_triangle n k with q|q|q <;> cases q

/-- The corner contributes two darts, one extra edge and one extra node orbit. -/
theorem corner_planar (n : G.node (G.node x) ≠ x) (h : G.Planar) :
    (cornerMap n).Planar := by
  have e := corner_edges n
  have a := corner_nodes n
  have f := corner_faces n
  have c := corner_components n
  unfold Planar genus eulerLhs eulerRhs at *
  rw [Fintype.card_sum,show Fintype.card Bool = 2 by decide]
  omega

end Frontier

end Xinghan.Plane
