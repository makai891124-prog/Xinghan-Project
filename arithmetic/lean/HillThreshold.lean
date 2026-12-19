import HillRise

namespace Xinghan.Hill
open PrimeStep PeakDescent Finset
open scoped Classical

variable {m a r u v B : ℕ}

/-- Below the first possible diamond, branch detection only requires two
ordinary sum representations, plus at most two rays back to m. -/
theorem Rise.short_exit (ha : Rise m a) (hm : 2 < m) (hr : r < a+6) :
    Exit m r ↔ Near m r ∧ Double r := by
  constructor
  · intro e
    have hg := hm.trans e.gt
    obtain ⟨u,v,f,g,d,n⟩ := e
    have ef := (ray_iff hg).mpr f
    have eg := (ray_iff hg).mpr g
    refine ⟨?_,u,v,ef,eg,fun h => n (h ▸ d)⟩
    have := ef.1
    rcases ha.first_layer hm d (by omega) with h|h
    · exact .inl (h ▸ ef)
    · exact .inr ⟨u,ef,h⟩
  · rintro ⟨b,x,y,ex,ey,ne⟩
    have g : ∃ z, Ray r z ∧ Drain z m := by
      rcases b with b|⟨z,k,w⟩
      · exact ⟨m,b,.stop m⟩
      · exact ⟨z,k,.cons ((ray_iff (by have := w.1; omega)).mp w) (.stop m)⟩
    obtain ⟨z,ez,dz⟩ := g
    have hg : 2 < r := by have := ez.1; omega
    by_cases h : z = x
    · exact ⟨z,y,(ray_iff hg).mp ez,(ray_iff hg).mp ey,dz,
        fun d => ne (h.symm.trans (ha.unique hm hr ez ey dz d))⟩
    · exact ⟨z,x,(ray_iff hg).mp ez,(ray_iff hg).mp ex,dz,
        fun d => h (ha.unique hm hr ez ex dz d)⟩

theorem Rise.first_test (ha : Rise m a) (hm : 2 < m) (hr : r < a+6) :
    First m r ↔ Near m r ∧ Double r ∧ ∀ t < r, Near m t → ¬Double t := by
  refine ⟨fun ⟨e,f⟩ => ?_,fun ⟨n,d,p⟩ => ?_⟩
  · obtain ⟨n,d⟩ := (ha.short_exit hm hr).mp e
    exact ⟨n,d,fun t l r h => f t l ((ha.short_exit hm (l.trans hr)).mpr ⟨r,h⟩)⟩
  · refine ⟨(ha.short_exit hm hr).mpr ⟨n,d⟩,fun t l e => ?_⟩
    exact (ha.short_exit hm (l.trans hr)).mp e |>.elim (p t l)

theorem Rise.lower (ha : Rise m a) (hm : 2 < m) (e : Exit m r) : a ≤ r := by
  have hr := e.gt
  obtain ⟨_,_,f,_,d,_⟩ := e
  exact (ha.floor hm (.cons f d)).resolve_left hr.ne'

theorem Rise.at_first (ha : Rise m a) (hm : 2 < m) :
    First m a ↔ Double a := by
  refine ⟨fun e => ((ha.short_exit hm (by omega)).mp e.1).2,fun d => ?_⟩
  exact ⟨(ha.short_exit hm (by omega)).mpr ⟨.inl ha.edge,d⟩,
    fun t ht e => ht.not_ge (ha.lower hm e)⟩

/-- A strictly more balanced representation at the first ascent suffices
to make the access height exact for the smallest missing sink. -/
theorem Rise.exact (ha : Rise m a) (hm : 2 < m) (hs : ¬Split m)
    (lower : ∀ k < m, Ground k) (hu : u < m) (g : Ray a u) :
    ∀ B, Cap B m ↔ a ≤ B := by
  have d : Double a := ⟨u,m,g,ha.edge,hu.ne⟩
  have h : 2 < a := by have := ha.edge.1; omega
  exact first_exact ((ha.at_first hm).mpr d) hm hs
    ((ray_iff h).mp ha.edge) ((ray_iff h).mp g) (.stop m) (lower _ hu)

/-- At height a, reaching m and detecting nonconfluence need not have
the same logical form. Reachability must attach to an old component. -/
theorem Rise.cap_at_first (ha : Rise m a) (hm : 2 < m) (hs : ¬Split m) :
    Cap a m ↔ ∃ y, Ray a y ∧ Cap (a-1) y := by
  have ha₀ : 2 < a := by have := ha.edge.1; omega
  have f := (ray_iff ha₀).mp ha.edge
  constructor
  · intro h
    by_contra! no
    have old (k : ℕ) (g : Cap a k) : Cap (a-1) k := by
      induction g with
      | zero => exact .zero
      | @up x y e b _ ih =>
        rcases b.eq_or_lt with l|l
        · subst x
          exact (no y ((ray_iff ha₀).mpr e) ih).elim
        · exact .up e (by omega) ih
      | down e _ _ ih => exact .down e ih.le ih
    obtain ⟨r,hr,e⟩ := must_exit hm hs (old m h)
    have := ha.lower hm e
    omega
  · rintro ⟨v,h,c⟩
    exact .down f le_rfl (.up ((ray_iff ha₀).mp h) le_rfl (c.mono (by omega)))

end Xinghan.Hill
