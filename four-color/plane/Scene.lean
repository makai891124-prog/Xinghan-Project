import DartCount

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable [Fintype D] {S : Finset V}

lemma simple_edge (hr : Neighbours R) (h : Drawing G k R) (m : Economical G R) :
    G.Plain := by
  refine G.plainP.mpr (fun x _ => ⟨h.flip x,fun e => ?_⟩)
  exact hr.diff _ _ (all_live hr h m x) (congrArg k e.symm)

lemma return_label (h : Drawing G k R) (i : D) : k (G.edge (G.node i)) = k i := by
  rw [←drawing_face h (G.edge (G.node i)),G.nodeK]

lemma label_in_set (hr : Neighbours R) (h : Drawing G k R) (m : Economical G R)
    (hs : CoversNames R S) (i : D) : k i ∈ S :=
  (hs _ _ (all_live hr h m i)).1

lemma no_isolated_face (hr : Neighbours R) (h : Drawing G k R) (m : Economical G R)
    (hs : CoversNames R S) (deg : ∀ a ∈ S, 1 < (friends R S a).card) (i : D) :
    G.face i ≠ i := by
  intro fixed
  have only {j : D} (q : G.cface i j) : j = i := by
    induction q with
    | refl => rfl
    | tail _ t ih => rw [←t,ih,fixed]
  have same (y : V) (hy : y ∈ friends R S (k i)) : y = k (G.edge i) := by
    obtain ⟨j,hj,e⟩ := h.edge _ _ (friend_mem.mp hy).2
    rw [only ((h.region _ _).mp hj.symm)] at e
    exact e.symm
  obtain ⟨x,hx,y,hy,n⟩ := Finset.one_lt_card.mp (deg _ (label_in_set hr h m hs i))
  exact n ((same _ hx).trans (same _ hy).symm)

theorem node_bound (hr : Neighbours R) (h : Drawing G k R) (m : Economical G R)
    (hs : CoversNames R S) (deg : ∀ a ∈ S, 1 < (friends R S a).card) :
    3 * fcard G.node Set.univ ≤ Fintype.card D := by
  apply orbit_three G.node G.nodeI
  · intro i e
    have n := hr.diff _ _ (all_live hr h m i)
    have a := return_label h i
    rw [e] at a
    exact n a.symm
  · intro i e
    have b := return_label h (G.node i)
    rw [e] at b
    have d : G.node i = G.edge i := no_parallel hr h m b.symm
      ((return_label h i).trans (congrArg k (h.flip i)).symm)
    have t := G.nodeK i
    rw [d,h.flip] at t
    exact no_isolated_face hr h m hs deg i t

theorem face_bound (hr : Neighbours R) (h : Drawing G k R) (m : Economical G R)
    (hs : CoversNames R S) : fcard G.face Set.univ ≤ S.card := by
  let P := Parts (frel G.face)
  let _ : Fintype P := Fintype.ofFinite P
  let r := surjInv (block_surj (frel G.face))
  let key : P → S := fun u => ⟨k (r u),label_in_set hr h m hs _⟩
  have inj : Injective key := by
    intro x y e
    have hf : G.cface (r x) (r y) := (h.region _ _).mp (congrArg Subtype.val e)
    have t := (block_eq (fconnect_sym G.faceI) _ _).mpr hf
    exact (surjInv_eq (block_surj (frel G.face)) x).symm.trans
      (t.trans (surjInv_eq (block_surj (frel G.face)) y))
  have a : Fintype.card P = fcard G.face Set.univ := count_parts _
  have b : Fintype.card S = S.card := Fintype.card_coe S
  rw [←a,←b]
  exact Fintype.card_le_of_injective key inj

end Xinghan.Plane
