import Reanchor

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {D : Type} [Fintype D] {G : Hypermap D} {k : D → Color} {σ : D → D}


def patch (G : Hypermap D) (σ : D → D) (f : D → Color) : Finset D :=
  Finset.univ.filter (inside G f σ)

lemma in_patch {x : D} : x ∈ patch G σ k ↔ inside G k σ x := by simp [patch]

lemma all_inside (h : G.Plain) (hs : Origins G σ)
    (edge : ∀ x, inside G k σ x → inside G k σ (G.edge x)) : Spans G (blank k) := by
  have step (x y : D) (p : G.glink x y) (hx : inside G k σ x) : inside G k σ y := by
    rcases p with rfl|rfl|rfl
    · exact edge x hx
    · have hf : G.cface (G.edge (G.node x)) x := connect_of_rel (G.nodeK x)
      have hz := edge _ (inside_along hs hx (gate_face _ (G.cfaceC.mp hf)))
      rwa [G.plain_eq h] at hz
    · exact inside_along hs hx (connect_of_rel (Or.inl rfl))
  have all (x : D) : inside G k σ x := by
    apply mem_of_connect_of_forward (a := {t | inside G k σ t}) step (hs.localTo x)
    change inside G k σ (σ x)
    unfold inside
    rw [hs.same (hs.localTo x)]
  intro x
  have p := all (G.edge x)
  unfold inside at p
  rw [← hs.same (connect_of_rel (G.glinkE x))] at p
  exact connect_trans (gate_sym h _ _ _ (all x)) p

/-- Given any colouring, extend the reached patch to a spanning one,
    without altering even the nonzero colours in the original patch. -/
theorem anchored_patch (h : G.Plain) (hs : Origins G σ) (hk : G.Coloring k) :
    ∃ f, G.Coloring f ∧ Spans G (blank f) ∧ ∀ x, inside G k σ x → f x = k x := by
  let C := Finset.univ.filter fun f => G.Coloring f ∧ ∀ x, inside G k σ x → f x = k x
  have ne : C.Nonempty :=
    ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk,fun _ _ => rfl⟩⟩
  obtain ⟨f,hf,top⟩ := Finset.exists_max_image C (fun f => (patch G σ f).card) ne
  obtain ⟨col,keep⟩ := (Finset.mem_filter.mp hf).2
  refine ⟨f,col,all_inside h hs ?_,keep⟩
  intro x hx
  by_contra he
  let g := swap_out G f σ (f (G.edge x))
  have hg : g ∈ C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,outside_colouring h hs col _,?_⟩
    intro t ht
    exact (keep_swap _ _ _ _ _ (maintain_inside hs keep ht)).trans (keep t ht)
  have sub : patch G σ f ⊆ patch G σ g :=
    fun _ ht => in_patch.mpr (maintain_inside hs (keep_swap _ _ _ _) (in_patch.mp ht))
  have lt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr
    ⟨G.edge x,in_patch.mpr (new_inside hs x hx he),fun hit => he (in_patch.mp hit)⟩)
  exact (Nat.not_lt_of_le (top _ hg)) lt

theorem basic_origins (G : Hypermap D) : Origins G (anchor G) :=
  ⟨fun _ => (block_eq G.glinkC _ _).mp (surjInv_eq (block_surj _) _),
    fun {_ _} => anchor_eq⟩

/-- A solution exists with spanning pins whenever a solution exists at all. -/
theorem spanning_iff (hp : G.Planar) (h : G.PlainCubic) :
    G.FourColorable ↔ ∃ b u, Pins G b ∧ Spans G b ∧ Flux G b u ∧ Balanced G b u := by
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨f,hf,span,_⟩ := anchored_patch h.plain (basic_origins G) hk
    exact ⟨_,_,chosen hf,span,oriented hf h,balanced_polar hf h⟩
  · rintro ⟨_,_,hb,_,hu,good⟩
    exact colour_pins hp h hb hu good

end Xinghan.Plane
