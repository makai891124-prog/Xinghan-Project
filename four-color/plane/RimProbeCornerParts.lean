import RimProbePartCounts

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V D : Type} {G : Hypermap D} {k : D → V} {R Q : V → V → Prop} {x i j : D}

variable {n : G.node (G.node x) ≠ x} {r s : D ⊕ Bool}

variable [Fintype D]

lemma corner_reach (n : G.node (G.node x) ≠ x) (g : G.gcomp i j) :
    (cornerMap n).gcomp (.inl i) (.inl j) := by
  let H := cornerMap n
  induction g with
  | refl => exact connect_refl _
  | @tail a b _ t h =>
    apply connect_trans h
    rcases t with e|e|e
    · subst b
      exact connect_of_rel (H.glinkE (.inl a))
    · subst b
      apply H.glinkC
      have v : H.gcomp (.inl (G.node a)) (.inl (G.edge (G.node a))) :=
        connect_of_rel (H.glinkE _)
      apply connect_trans v
      have s := H.gcomp_of_cface (lift_corner n (G.edge (G.node a)))
      rw [G.nodeK] at s
      exact s
    · subst b
      exact H.gcomp_of_cface (lift_corner n _)

lemma corner_components (n : G.node (G.node x) ≠ x) :
    nComp (cornerMap n).glink Set.univ ≤ nComp G.glink Set.univ := by
  apply parts_le (p:=Sum.inl) G.glinkC (cornerMap n).glinkC (fun _ _ => corner_reach n)
  intro r
  exact ⟨_,(cornerMap n).gcomp_of_cface ((cornerMap n).cfaceC.mp (back_walk n r))⟩

lemma corner_faces (n : G.node (G.node x) ≠ x) :
    fcard G.face Set.univ ≤ fcard (cornerMap n).face Set.univ := by
  apply parts_le (p:=cornerBack G x) (cornerMap n).cface_sym G.cface_sym (fun _ _ => project_face)
  exact fun i => ⟨.inl i,connect_refl _⟩

def edgeBack (x : D) : D ⊕ Bool → D
  | .inl i => i
  | .inr _ => x

lemma corner_edges (n : G.node (G.node x) ≠ x) :
    fcard G.edge Set.univ < fcard (cornerMap n).edge Set.univ := by
  refine parts_more (p:=edgeBack x) (cornerMap n).cedge_sym G.cedge_sym ?_
    (fun i => ⟨.inl i,connect_refl _⟩) (u:=.inl x) (v:=.inr true) (connect_refl _) ?_
  · intro i j q
    induction q with
    | refl => exact connect_refl _
    | @tail i j _ e h =>
      rw [←e]
      cases i with
      | inl w => exact connect_trans h (fconnect1 _ _)
      | inr b => exact h
  have old {r : D ⊕ Bool} (h : (cornerMap n).cedge (.inl x) r) : ∃ i, r = .inl i := by
    induction h with
    | refl => exact ⟨x,rfl⟩
    | tail _ e ih =>
      obtain ⟨i,rfl⟩ := ih
      exact ⟨G.edge i,e.symm⟩
  intro k
  obtain ⟨i,t⟩ := old k
  cases t

end Frontier

end Xinghan.Plane
