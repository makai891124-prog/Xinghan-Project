import Target

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {D T : Type} {r : D → D → Prop} {R : D × T → D × T → Prop}


/-- Every upstairs component can be reached from some lift of a representative. -/
theorem above (hs : ConnectSym r) (hS : ConnectSym R)
    (step : ∀ x y, r x y → ∀ t : T, ∃ u, R (x,t) (y,u))
    (j : Parts r → D) (hj : RightInverse j (block r)) (w : Parts R) :
    ∃ b t, block R (j b,t) = w := by
  obtain ⟨⟨x,a⟩,rfl⟩ := block_surj R w
  have h := (block_eq hs x _).mp (hj (block r x)).symm
  obtain ⟨t,ht⟩ := lift_path step h a
  exact ⟨block r x,t,((block_eq hS _ _).mpr ht).symm⟩

variable [Fintype D] [Fintype T]

theorem at_most (hs : ConnectSym r) (hS : ConnectSym R)
    (step : ∀ x y, r x y → ∀ t : T, ∃ u, R (x,t) (y,u)) :
    nComp R Set.univ ≤ nComp r Set.univ * Fintype.card T := by
  let j := surjInv (block_surj r)
  let f : Parts r × T → Parts R := fun q => block R (j q.1,q.2)
  have h : Surjective f := by
    intro w
    obtain ⟨b,t,h⟩ := above hs hS step j (surjInv_eq (block_surj r)) w
    exact ⟨(b,t),h⟩
  have := Fintype.card_le_of_surjective f h
  rwa [Fintype.card_prod,count_parts,count_parts] at this

lemma count_flat {f : D → D} {u : D → T → T} (hf : Injective f)
    (hF : Injective (stepMap f u)) (h : Returns f u) :
    fcard (stepMap f u) Set.univ = fcard f Set.univ * Fintype.card T := by
  apply le_antisymm _ (more_orbits hf hF h)
  apply at_most (fconnect_sym hf) (fconnect_sym hF)
  rintro x _ rfl t
  exact ⟨u x t,rfl⟩

/-- On a connected base a single transitive fibre joins the whole cover. -/
theorem together [Nonempty T] (hs : ConnectSym r) (hS : ConnectSym R)
    (step : ∀ x y, r x y → ∀ t : T, ∃ u, R (x,t) (y,u)) (one : nComp r Set.univ = 1)
    (x : D) (h : ∀ a b : T, connect R (x,a) (x,b)) :
    nComp R Set.univ = 1 := by
  let a := Classical.arbitrary T
  rw [← count_parts, Fintype.card_eq_one_iff]
  refine ⟨block R (x,a),?_⟩
  rintro w
  obtain ⟨⟨y,t⟩,rfl⟩ := block_surj R w
  have hc := connect_of_nComp_eq_one hs one (Set.mem_univ y) (Set.mem_univ x)
  obtain ⟨v,hv⟩ := lift_path step hc t
  exact (block_eq hS _ _).mpr (connect_trans hv (h v a))

/-- Over each base component all sheets stay separate, or all are joined.
    For prime cyclic holonomy there is no third case. -/
theorem count_split [Nonempty T] (hs : ConnectSym r) (hS : ConnectSym R)
    (step : ∀ x y, r x y → ∀ t : T, ∃ u, R (x,t) (y,u))
    (proj : ∀ x y a b, connect R (x,a) (y,b) → connect r x y)
    (j : Parts r → D) (hj : RightInverse j (block r))
    (bad : Parts r → Prop)
    (glue : ∀ q, bad q → ∀ a b, connect R (j q,a) (j q,b))
    (sep : ∀ q, ¬ bad q → ∀ a b, connect R (j q,a) (j q,b) → a = b) :
    nComp R Set.univ =
      Fintype.card {q // bad q} + Fintype.card {q // ¬ bad q} * Fintype.card T := by
  let a := Classical.arbitrary T
  let U := {q // bad q} ⊕ ({q // ¬ bad q} × T)
  let f : U → Parts R := Sum.elim (fun b => block R (j b.val,a))
    (fun c => block R (j c.1.val, c.2))
  have det {b c : Parts r} {t v : T} (e : block R (j b,t) = block R (j c,v)) : b = c := by
    have e' := (block_eq hs _ _).mpr (proj _ _ _ _ ((block_eq hS _ _).mp e))
    rwa [hj b,hj c] at e'
  have inj : Injective f := by
    rintro (b|⟨b,t⟩) (c|⟨c,v⟩) e
    · exact congrArg Sum.inl (Subtype.ext (det e))
    · exact False.elim (c.property ((det e : b.val = c.val) ▸ b.property))
    · exact False.elim (b.property ((det e : b.val = c.val).symm ▸ c.property))
    · have he : b = c := Subtype.ext (det e)
      subst c
      have ht := sep b.val b.property t v ((block_eq hS _ _).mp e)
      rw [ht]
  have onto : Surjective f := by
    intro w
    obtain ⟨q,t,rfl⟩ := above hs hS step j hj w
    by_cases h : bad q
    · exact ⟨Sum.inl ⟨q,h⟩,(block_eq hS _ _).mpr (glue q h a t)⟩
    · exact ⟨Sum.inr (⟨q,h⟩,t),rfl⟩
  have hv := Fintype.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)
  unfold U at hv
  rw [Fintype.card_sum,Fintype.card_prod,count_parts] at hv
  exact hv.symm

end Xinghan.Plane
