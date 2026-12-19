import HillEscape

namespace Xinghan.Hill
open PrimeStep PeakDescent Finset
open scoped Classical

def Offset (m q : ℕ) := 3 ≤ q ∧ q.Prime ∧ (2*m+q).Prime

/-- The first possible upward neighbour of a terminal. -/
structure Rise (m a : ℕ) : Prop where
  edge : Ray a m
  least : ∀ z, Ray z m → a ≤ z

def Double (r : ℕ) := ∃ u v, Ray r u ∧ Ray r v ∧ u ≠ v

def Near (m r : ℕ) := Ray r m ∨ ∃ z, Ray r z ∧ Ray z m

theorem ray_offset (m q : ℕ) : Ray (m+q) m ↔ Offset m q := by
  rw [Ray,show m+q+m=2*m+q by omega,show m+q-m=q by omega,Offset]
  constructor
  · rintro ⟨e,p,q⟩
    exact ⟨by omega,q,p⟩
  · rintro ⟨e,p,q⟩
    exact ⟨by omega,q,p⟩

theorem rise_offset (m q : ℕ) :
    Rise m (m+q) ↔ Offset m q ∧ ∀ p < q, ¬Offset m p := by
  constructor
  · intro h
    refine ⟨(ray_offset _ _).mp h.edge,fun p hp e => ?_⟩
    have := h.least _ ((ray_offset _ _).mpr e)
    omega
  · rintro ⟨e,h⟩
    refine ⟨(ray_offset _ _).mpr e,fun z hz => ?_⟩
    have hl := hz.1
    by_contra! f
    apply h (z-m) (by omega)
    apply (ray_offset _ _).mp
    rwa [show m+(z-m)=z by omega]

theorem exists_rise {m : ℕ} (hm : 2 < m) (hs : ¬Split m) (h : PrimeReach m) :
    ∃ a, Rise m a := by
  obtain ⟨B,hB⟩ := reach_iff.mp h
  obtain ⟨q,p,b,t,_⟩ := overshoot hB hm hs
  have hit : ∃ a, Ray a m :=
    ⟨m+q,(ray_offset _ _).mpr ⟨b,p,by rwa [add_comm]⟩⟩
  exact ⟨Nat.find hit,Nat.find_spec hit,fun _ u => Nat.find_min' hit u⟩

variable {m a r u v : ℕ}

theorem Rise.floor (ha : Rise m a) (hm : 2 < m) (d : Drain u m) :
    u=m ∨ a ≤ u := by
  rcases (drains_le d).eq_or_lt with e|h
  · exact .inl e.symm
  obtain ⟨z,b,f⟩ := last_step d h
  exact .inr ((ha.least z ((ray_iff (hm.trans f.lt)).mpr f)).trans b)

theorem Rise.first_layer (ha : Rise m a) (hm : 2 < m) (d : Drain u m)
    (hu : u < a+3) : u=m ∨ Ray u m := by
  cases d with
  | stop => exact .inl rfl
  | @cons _ z _ e f =>
    have hv := ((ray_iff (hm.trans_le ((drains_le f).trans e.lt.le))).mpr e)
    have := hv.1
    rcases ha.floor hm f with h|h
    · exact .inr (h ▸ hv)
    · omega

private theorem par {m u v : ℕ} (e : Ray m u) (f : Ray m v) : ¬Ray u v := by
  have h := e.1
  have k := f.1
  have op := e.2.1.eq_two_or_odd.resolve_left (by omega)
  have oq := f.2.1.eq_two_or_odd.resolve_left (by omega)
  intro g
  have := g.1
  have or' := g.2.1.eq_two_or_odd.resolve_left (by omega)
  omega

/-- Whenever a direct ascent has a second decomposition that still
reaches m, its smaller summand is at most r-a-3. -/
theorem Rise.other (ha : Rise m a) (hm : 2 < m) (h : Ray r m) (g : Ray r u)
    (hne : u ≠ m) (d : Drain u m) : a+3 ≤ u ∧ (r-u)+a+3 ≤ r := by
  have hu := g.1
  have l : a+3 ≤ u := le_of_not_gt fun t =>
    par g h ((ha.first_layer hm d t).resolve_left hne)
  exact ⟨l,by omega⟩

theorem Rise.direct_conflict (ha : Rise m a) (hm : 2 < m) (hs : ¬Split m)
    (h : Ray r m) (g : Ray r u) (hne : u ≠ m) (hu : r < (r-u)+a+3) :
    ¬JoinAt r := by
  have hr := h.1
  intro j
  obtain ⟨z,b,d⟩ := j m u ((ray_iff (by omega)).mp h) ((ray_iff (by omega)).mp g)
  cases b with
  | stop => exact hu.not_ge (ha.other hm h g hne d).2
  | cons e _ => exact terminal hm hs _ e

private theorem clash (ha : Rise m a) (hm : 2 < m) (hr : r < a+6)
    (f : Ray r u) (g : Ray r v) (d : Drain u m) (e : Drain v m)
    (h : u < v) : False := by
  have h₀ := ha.edge.1
  have h₁ := f.1
  have h₂ := g.1
  have hu : Ray u m := by
    rcases ha.first_layer hm d (by omega) with eq|b
    · subst u
      exact (par g f ((ha.first_layer hm e (by omega)).resolve_left (by omega))).elim
    · exact b
  have hv := (ha.first_layer hm e (by omega)).resolve_left (by have := hu.1; omega)
  have ha₁ := ha.least _ hu
  have ha₂ := ha.least _ hv
  have op := f.2.2.eq_two_or_odd.resolve_left (by omega)
  have oq := g.2.2.eq_two_or_odd.resolve_left (by omega)
  have ep : r-u=5 := by omega
  have eq : v+3=r := by omega
  have fork : EndFork r u v := ⟨f,g,by omega,h,eq⟩
  exact fork.short (.inl ep) ⟨m,by omega,.inl hu,.inl hv⟩

theorem Rise.unique (ha : Rise m a) (hm : 2 < m) (hr : r < a+6)
    (f : Ray r u) (g : Ray r v) (d : Drain u m) (e : Drain v m) :
    u = v := by
  rcases lt_trichotomy u v with h|h|h
  · exact (clash ha hm hr f g d e h).elim
  · exact h
  · exact (clash ha hm hr g f e d h).elim

end Xinghan.Hill
