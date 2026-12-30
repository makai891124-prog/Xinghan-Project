import RimProbeCornerMap

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V D : Type} {G : Hypermap D} {k : D → V} {R Q : V → V → Prop} {x i j : D}

variable {n : G.node (G.node x) ≠ x} {r s : D ⊕ Bool}

def cornerBack (G : Hypermap D) (x : D) : D ⊕ Bool → D
  | .inl i => i
  | .inr true => G.face (G.edge x)
  | .inr false => G.node x

lemma back_walk (n : G.node (G.node x) ≠ x) (r : D ⊕ Bool) :
    (cornerMap n).cface r (.inl (cornerBack G x r)) := by
  cases r with
  | inl i => exact connect_refl _
  | inr b =>
    cases b
    · exact fconnect1 (cornerMap n).face _
    · exact fconnect1 (cornerMap n).face _

variable [Fintype D]

lemma back_corner (n : G.node (G.node x) ≠ x) (i : D) :
    cornerBack G x ((cornerMap n).face (.inl i)) = G.face i := by
  change cornerBack G x (cornerF G x (.inl i)) = G.face i
  rw [cornerF]
  split
  · rename_i h
    exact G.nodeI ((G.edgeK x).trans h.symm)
  split
  · rename_i h
    exact h.symm
  rfl

lemma lift_corner (n : G.node (G.node x) ≠ x) (i : D) :
    (cornerMap n).cface (.inl i) (.inl (G.face i)) := by
  exact connect_trans (fconnect1 (cornerMap n).face (.inl i))
    (by rw [←back_corner n i]; exact back_walk n _)

lemma lift_face (n : G.node (G.node x) ≠ x) (p : G.cface i j) :
    (cornerMap n).cface (.inl i) (.inl j) := by
  induction p with
  | refl => exact connect_refl _
  | tail _ e q =>
    rw [←e]
    exact connect_trans q (lift_corner n _)

lemma project_face (q : (cornerMap n).cface r s) :
    G.cface (cornerBack G x r) (cornerBack G x s) := by
  induction q with
  | refl => exact connect_refl _
  | @tail i j _ e ih =>
    rw [←e]
    cases i with
    | inl v =>
      rw [back_corner]
      exact connect_trans ih (fconnect1 _ _)
    | inr b => cases b <;> exact ih

theorem corner_region (h : Drawing G k R) (n : G.node (G.node x) ≠ x)
    (r s : D ⊕ Bool) :
    k (cornerBack G x r) = k (cornerBack G x s) ↔ (cornerMap n).cface r s := by
  rw [h.region]
  refine ⟨fun e => ?_,project_face⟩
  exact connect_trans (back_walk n r)
    (connect_trans (lift_face n e) ((cornerMap n).cfaceC.mp (back_walk n s)))

end Frontier

end Xinghan.Plane
