import Growth

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {D : Type} [Fintype D] {G : Hypermap D} {b : D → Bool}


theorem step_all (hp : G.Plain) (edge : ∀ x, reached G b x → reached G b (G.edge x))
    (x y : D) (h : G.glink x y) (hr : reached G b x) : reached G b y := by
  rcases h with rfl|rfl|rfl
  · exact edge x hr
  · have hf : G.cface (G.edge (G.node x)) x := by
      exact connect_of_rel (G.nodeK x)
    have hy := (reach_face b hf).mpr hr
    have hz := edge _ hy
    rwa [G.plain_eq hp] at hz
  · exact along hr (connect_of_rel (Or.inl rfl))

def region (G : Hypermap D) (b : D → Bool) : Finset D :=
  Finset.univ.filter (reached G b)

lemma region_spec (x : D) : x ∈ region G b ↔ reached G b x := by simp [region]

/-- Existence of a marked independent set whose incident edges connect
    all faces of each component. No colouring is used. -/
theorem spanning_pins (h : G.Plain) (hbr : G.Bridgeless) :
    ∃ b, Pins G b ∧ Spans G b := by
  let C := Finset.univ.filter (Pins G)
  have hC : C.Nonempty := by
    have h0 : Pins G (fun _ => false) := ⟨fun _ => rfl,fun _ _ => rfl⟩
    exact ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0⟩⟩
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image C (fun b => (region G b).card) hC
  have pin := (Finset.mem_filter.mp hb).2
  refine ⟨b,pin,?_⟩
  have edge (x : D) (hx : reached G b x) : reached G b (G.edge x) := by
    by_contra ho
    let y := G.edge x
    have hm := hmax _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,offer_pins h pin hbr ho⟩)
    have sub : region G b ⊆ region G (offer G b y) := by
      intro t ht
      exact (region_spec t).mpr (keep y ((region_spec t).mp ht))
    have hit : reached G (offer G b y) y :=
      along (keep y hx) (connect_of_rel
        (Or.inr ⟨rfl,Or.inr ((offer_at _ _ _ _).mpr (Or.inr (connect_refl _)))⟩))
    have lt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr
      ⟨y,(region_spec y).mpr hit,fun e => ho ((region_spec y).mp e)⟩)
    exact (not_lt_of_ge hm) lt
  have all (x : D) : reached G b x := by
    have ha : G.gcomp (anchor G x) x :=
      (block_eq G.glinkC _ _).mp (surjInv_eq (block_surj _) _)
    exact mem_of_connect_of_forward (a := {t | reached G b t})
      (step_all h edge) ha (start_here G b x)
  intro x
  have p := all (G.edge x)
  unfold reached at p
  rw [← anchor_eq (G := G) (connect_of_rel (G.glinkE x))] at p
  exact connect_trans (gate_sym h b _ _ (all x)) p

end Xinghan.Plane
