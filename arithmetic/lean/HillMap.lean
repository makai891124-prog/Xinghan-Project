import HillEleven

namespace Xinghan.Hill
open PrimeStep PeakDescent Finset
open scoped Classical

variable {m a r u v B : ℕ}

/-- These are the entire paths in the first eleven layers of this
congruence class. Every test only asks whether a displayed prime edge exists. -/
def Mark (m a r u : ℕ) := Table m a r u ∧ Ray r u ∧ (u=a+5 ∨ u=a+7 → Ray u a)

private theorem fall {x y : ℕ} (e : Ray x y) : Fall x y :=
  (ray_iff (by have := e.1; omega)).mp e

theorem Mark.walk (ha : Rise m a) (w : Mark m a r u) : Drain u m := by
  have c := Drain.cons (fall ha.edge) (.stop m)
  rcases w.1 with ⟨_,e⟩|⟨_,e⟩|⟨_,e⟩|⟨_,e⟩
  · exact e.symm ▸ Drain.stop m
  · exact e.symm ▸ c
  · exact .cons (fall (w.2.2 (.inl e))) c
  · exact .cons (fall (w.2.2 (.inr e))) c

theorem Rise.marked (ha : Rise m a) (hm : 2 < m) (h₀ : m%3 ≠ 0)
    (h₁ : m+3 < a) (hr : r < a+11) :
    Mark m a r u ↔ Ray r u ∧ Drain u m := by
  refine ⟨fun h => ⟨h.2.1,h.walk ha⟩,?_⟩
  rintro ⟨e,d⟩
  refine ⟨ha.table hm h₀ h₁ e d hr,e,?_⟩
  intro k
  have := e.1
  rcases ha.level_eight hm h₀ h₁ d (by omega) with w|⟨w,_⟩|⟨_,w⟩
  · omega
  · omega
  · exact w

theorem Rise.map (ha : Rise m a) (hm : 2 < m) (h₀ : m%3 ≠ 0)
    (h₁ : m+3 < a) (hr : r < a+11) :
    Exit m r ↔ (∃ u, Mark m a r u) ∧ Double r := by
  constructor
  · intro h
    have hg := hm.trans h.gt
    obtain ⟨u,v,e,f,d,c⟩ := h
    have em := (ray_iff hg).mpr e
    exact ⟨⟨u,(ha.marked hm h₀ h₁ hr).mpr ⟨em,d⟩⟩,
      u,v,em,(ray_iff hg).mpr f,fun g => c (g ▸ d)⟩
  · rintro ⟨⟨z,w⟩,u,v,e,f,g⟩
    obtain ⟨l,d⟩ := (ha.marked hm h₀ h₁ hr).mp w
    have k := ha.eleven hm h₀ h₁ hr
    by_cases b : z=u
    · exact ⟨z,v,fall l,fall f,d,fun t =>
        k ⟨z,v,l,f,fun i => g (b.symm.trans i),d,t⟩⟩
    · exact ⟨z,u,fall l,fall e,d,fun t => k ⟨z,u,l,e,b,d,t⟩⟩

theorem Rise.delay_five (ha : Rise m a) (hm : 2 < m) (hs : ¬Split m)
    (h₀ : m%3 ≠ 0) (h₁ : m+3 < a) (nd : ¬Double a) (c : Cap B m) :
    a+5 ≤ B := by
  by_contra! l
  obtain ⟨r,h,e⟩ := must_exit hm hs c
  obtain ⟨⟨u,t,_⟩,d⟩ := (ha.map hm h₀ h₁ (by omega)).mp e
  unfold Table at t
  exact nd ((show r=a by omega) ▸ d)

/-- No descent-edge can use a smaller summand in this case. -/
theorem Rise.least_sum (ha : Rise m a) (h : a=m+3 ∨ a=m+5 ∧ a%3=0)
    (e : Ray a u) : u ≤ m := by
  have := ha.edge.1
  rcases h with l|⟨l,k⟩
  · have := e.1
    omega
  · have := e.1
    have q := e.2.2.eq_two_or_odd.resolve_left (by omega)
    have p := nonzero_here e.2.1 (by omega)
    omega
where
  nonzero_here {x : ℕ} (p : x.Prime) (b : 3 < x) : x%3 ≠ 0 := by
    intro t
    have := p.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero t)
    omega

theorem Rise.exact_low (ha : Rise m a) (hm : 2 < m) (hs : ¬Split m)
    (lower : ∀ k < m, Ground k) (h : a=m+3 ∨ a=m+5 ∧ a%3=0) :
    Cap a m ↔ Double a := by
  constructor
  · intro c
    obtain ⟨r,l,e⟩ := first_bounded hm hs c
    have := l.antisymm (ha.lower hm e.1)
    exact (ha.at_first hm).mp (this ▸ e)
  · rintro ⟨u,v,e,f,g⟩
    by_cases b : u=m
    · have k : v < m := lt_of_le_of_ne (ha.least_sum h f) (by omega)
      exact (ha.exact hm hs lower k f _).mpr le_rfl
    · exact (ha.exact hm hs lower (lt_of_le_of_ne (ha.least_sum h e) b) e _).mpr le_rfl

end Xinghan.Hill
