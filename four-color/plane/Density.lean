import Scene

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S : Finset V}

/-- Planar edge bound expressed without division. At least two distinct
    neighbours per vertex suffice. Isolated labels need not be realized. -/
theorem plane_density (hr : Neighbours R) (hg : Drawn R)
    (hs : CoversNames R S) (ns : S.Nonempty) {r : ℕ} (two : 2 ≤ r)
    (deg : ∀ a ∈ S, r ≤ (friends R S a).card) :
    r * S.card + 12 ≤ 6 * S.card := by
  obtain ⟨D,ft,G,k,h,m⟩ := cheapest hg
  have hd := count_links h r deg
  have hn := node_bound hr h m hs (fun a ha => two.trans (deg a ha))
  have hf := face_bound hr h m hs
  have he := two_sides (simple_edge hr h m)
  have eu := G.evenGenus
  have q : Fintype.card (Side G) = fcard G.edge Set.univ := count_parts _
  rw [q] at he
  have pos := Nat.mul_pos (by omega : 0 < r) (Finset.card_pos.mpr ns)
  have nt : Nonempty D := Fintype.card_pos_iff.mp (pos.trans_le hd)
  obtain ⟨x⟩ := nt
  let _ : Fintype (Parts G.glink) := Fintype.ofFinite _
  have many : 0 < nComp G.glink Set.univ := by
    rw [←count_parts]
    exact Fintype.card_pos_iff.mpr ⟨block G.glink x⟩
  unfold EvenGenus eulerLhs eulerRhs at eu
  rw [show G.genus = 0 from h.planar] at eu
  omega

theorem low_vertex (hr : Neighbours R) (hg : Drawn R)
    (hs : CoversNames R S) (ns : S.Nonempty) :
    ∃ x ∈ S, (friends R S x).card ≤ 5 := by
  by_contra bad
  have deg (x : V) (hx : x ∈ S) : 6 ≤ (friends R S x).card :=
    Nat.lt_of_not_ge (fun h => bad ⟨x,hx,h⟩)
  have e := plane_density hr hg hs ns (by decide) deg
  omega

theorem nonadjacent_five (hr : Neighbours R) (hg : Drawn R)
    (size : S.card = 5) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬R a b := by
  by_contra bad
  let J := fun a b => a ∈ S ∧ b ∈ S ∧ R a b
  have hJ : Neighbours J :=
    ⟨fun a b e => ⟨e.2.1,e.1,hr.back _ _ e.2.2⟩,fun _ _ e => hr.diff _ _ e.2.2⟩
  have bound : CoversNames J S := fun _ _ e => ⟨e.1,e.2.1⟩
  have deg (x : V) (hx : x ∈ S) : 4 ≤ (friends J S x).card := by
    have sub : S.erase x ⊆ friends J S x := by
      intro y hy
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hy
      exact friend_mem.mpr ⟨mem,hx,mem,by
        by_contra n
        exact bad ⟨x,hx,y,mem,ne.symm,n⟩⟩
    have e := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem hx,size] at e
    exact e
  have e := plane_density hJ (fewer_edges hg (fun _ _ t => t.2.2))
    bound (Finset.card_pos.mp (by omega)) (by decide) deg
  omega

end Xinghan.Plane
