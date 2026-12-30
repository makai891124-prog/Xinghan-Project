import Change

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable [Fintype D] {S : Finset V}

theorem orbit_four (f : D → D) (hf : Injective f) (hn : ∀ x, f x ≠ x)
    (hs : ∀ x, f (f x) ≠ x) (ht : ∀ x, f (f (f x)) ≠ x) :
    4 * fcard f Set.univ ≤ Fintype.card D := by
  let P := Parts (frel f)
  let _ : Fintype P := Fintype.ofFinite P
  have ec : (Finset.univ : Finset P).card = fcard f Set.univ :=
    (Finset.card_univ).trans (count_parts _)
  rw [←ec]
  apply count_bundles (block (frel f))
  intro p _
  obtain ⟨x,rfl⟩ := block_surj _ p
  let A : Finset D := {f (f (f x)),f (f x),f x,x}
  have size : A.card = 4 := by simp [A,hn,hs,ht]
  have sym : ConnectSym (frel f) := fconnect_sym hf
  have step (y : D) : block (frel f) (f y) = block (frel f) y :=
    ((block_eq sym _ _).mpr (fconnect1 f y)).symm
  rw [←size]
  apply Finset.card_le_card
  intro i hi
  simp only [A,Finset.mem_insert,Finset.mem_singleton] at hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rcases hi with rfl|rfl|rfl|rfl <;> simp only [step]

def NoTriple (R : V → V → Prop) : Prop :=
  ∀ i j k, R i j → R j k → R k i → False

theorem longer_nodes (hr : Neighbours R) (h : Drawing G k R) (m : Economical G R)
    (hs : CoversNames R S) (deg : ∀ a ∈ S, 1 < (friends R S a).card) (no : NoTriple R) :
    4 * fcard G.node Set.univ ≤ Fintype.card D := by
  have step (i : D) : R (k i) (k (G.node i)) := by
    have q := all_live hr h m (G.node i)
    rw [return_label h] at q
    exact hr.back _ _ q
  apply orbit_four G.node G.nodeI
  · intro i e
    exact hr.diff _ _ (step i) (congrArg k e.symm)
  · intro i e
    have b := return_label h (G.node i)
    rw [e] at b
    have d : G.node i = G.edge i := no_parallel hr h m b.symm
      ((return_label h i).trans (congrArg k (h.flip i)).symm)
    have t := G.nodeK i
    rw [d,h.flip] at t
    exact no_isolated_face hr h m hs deg i t
  · intro i e
    have t := step (G.node (G.node i))
    rw [e] at t
    exact no _ _ _ (step i) (step _) t

theorem triangle_free_budget (hr : Neighbours R) (hg : Drawn R)
    (hs : CoversNames R S) (ns : S.Nonempty) (no : NoTriple R)
    (deg : ∀ a ∈ S, 3 ≤ (friends R S a).card) : 8 ≤ S.card := by
  obtain ⟨D,ft,G,k,h,m⟩ := cheapest hg
  have hd := count_links h 3 deg
  have hn := longer_nodes hr h m hs (fun a ha => by have := deg a ha; omega) no
  have hf := face_bound hr h m hs
  have he := two_sides (simple_edge hr h m)
  have eu := G.evenGenus
  have q : Fintype.card (Side G) = fcard G.edge Set.univ := count_parts _
  rw [q] at he
  have pos := Nat.mul_pos (by omega : 0 < 3) (Finset.card_pos.mpr ns)
  have nt : Nonempty D := Fintype.card_pos_iff.mp (pos.trans_le hd)
  obtain ⟨x⟩ := nt
  let _ : Fintype (Parts G.glink) := Fintype.ofFinite _
  have many : 0 < nComp G.glink Set.univ := by
    rw [←count_parts]
    exact Fintype.card_pos_iff.mpr ⟨block G.glink x⟩
  unfold EvenGenus eulerLhs eulerRhs at eu
  rw [show G.genus = 0 from h.planar] at eu
  omega

end Xinghan.Plane
