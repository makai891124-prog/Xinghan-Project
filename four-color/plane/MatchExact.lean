import MatchSides

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {S U K W : Finset V} {x y i a b t : V}

variable {c d e h l : V} {f : V → Hue}

variable {u : Hue}

theorem replace_both (r : Neighbours R) (s : CoversNames R S)
    (k : TwinSides R x i a b c d e h l) (p : exteriorRow R x i a b e h f)
    (u₀ : u = f c ∨ u = f d) (u₁ : u ≠ f e) (u₂ : u ≠ f l) :
    ∃ g, fitsSides R a b e h g ∧ g i = u ∧ ∀ j, j ≠ x → j ≠ i → g j = f j := by
  have q := replace_first r s k p u₀ u₁ u₂
  obtain ⟨v,av,cv,dv⟩ := spare_of_three (f a) (f c) (f d)
  have uv : u ≠ v := fun m =>
    u₀.elim (fun e => cv (e.symm.trans m)) (fun e => dv (e.symm.trans m))
  let _ : DecidableEq Hue := fun i j => Classical.propDecidable (i = j)
  let g := resetAt (resetAt f i u) x v
  have fixed (j : V) (jx : j ≠ x) (ji : j ≠ i) : g j = f j := by simp [g,resetAt,jx,ji]
  refine ⟨g,⟨restore_vertex r s q (a:=v) ?_,?_,?_⟩,?_,fixed⟩
  case refine_2 =>
    rw [fixed a (r.diff _ _ k.xa).symm (r.diff _ _ k.ia).symm,
        fixed b (r.diff _ _ k.xb).symm (r.diff _ _ k.ib).symm]
    exact p.2.1
  case refine_3 =>
    rw [fixed e k.left.1 (r.diff _ _ k.ie).symm, fixed h k.right.1 (r.diff _ _ k.ih).symm]
    exact p.2.2
  case refine_4 => simp [g,resetAt,(r.diff _ _ k.xi).symm]
  intro m
  obtain ⟨j,w,t⟩ := Finset.mem_image.mp m
  rw [resetAt] at t
  split at t
  · exact uv t
  next n =>
    rcases k.west _ (friend_mem.mp w).2 with y|y|y|y|y
    · exact n y
    · exact av (y ▸ t)
    · exact av (p.2.1.trans (y ▸ t))
    · exact cv (y ▸ t)
    · exact dv (y ▸ t)


theorem extend_mismatch (r : Neighbours R) (s : CoversNames R S)
    (k : TwinSides R x i a b c d e h l) (p : exteriorRow R x i a b e h f)
    (n : ¬ sameUnordered f c d e l) :
    ∃ g, fitsSides R a b e h g ∧ ∀ j, j ≠ x → j ≠ i → g j = f j := by
  have t : ∃ u, (u = f c ∨ u = f d) ∧ u ≠ f e ∧ u ≠ f l := by
    by_contra! a₁
    have b₁ := (exterior_triangle r k p).2.2
    have s₁ : f c = f e ∨ f c = f l := or_iff_not_imp_left.mpr (a₁ _ (.inl rfl))
    have s₂ : f d = f e ∨ f d = f l := or_iff_not_imp_left.mpr (a₁ _ (.inr rfl))
    apply n
    rcases s₁ with j|j <;> rcases s₂ with m|m
    · exact (b₁ (j.trans m.symm)).elim
    · exact .inl ⟨j,m⟩
    · exact .inr ⟨j,m⟩
    · exact (b₁ (j.trans m.symm)).elim
  obtain ⟨_,u₀,u₁,u₂⟩ := t
  obtain ⟨g,z,_,w⟩ := replace_both r s k p u₀ u₁ u₂
  exact ⟨g,z,w⟩

theorem fits_iff_three [Fintype V] (r : Neighbours R) (s : CoversNames R S)
    (k : TwinSides R x i a b c d e h l) :
    (∃ f, fitsSides R a b e h f) ↔ 0 < threeSignals R x i a b c d e h l := by
  rw [three_positive r k]
  constructor
  · rintro ⟨f,t⟩
    exact ⟨f,fit_exterior _ _ t,fits_mismatch r k t⟩
  · rintro ⟨f,p,n⟩
    obtain ⟨g,z,_⟩ := extend_mismatch r s k p n
    exact ⟨g,z⟩

end Xinghan.Plane
