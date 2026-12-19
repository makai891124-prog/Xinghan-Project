import HillDiamond

namespace Xinghan.Hill
open PrimeStep PeakDescent Finset
open scoped Classical

variable {m a r u v : ℕ}

private theorem nonzero {x : ℕ} (h : x.Prime) (p : 3 < x) : x%3 ≠ 0 := by
  intro h₁
  have := h.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero h₁)
  omega

/-- With 3 excluded, every upward ray out of m has its parent in the
same residue class modulo six. -/
theorem Rise.modulo (ha : Rise m a) (h₀ : m%3 ≠ 0) (h₁ : m+3 < a)
    (e : Ray u m) : u%3 = 0 ∧ u%2 = a%2 := by
  have l := ha.least _ e
  have p := nonzero e.2.1 (by omega)
  have q := nonzero e.2.2 (by omega)
  have d := e.2.2.eq_two_or_odd.resolve_left (by omega)
  have d₀ := ha.edge.2.2.eq_two_or_odd.resolve_left (by omega)
  have hm : m%3=1 ∨ m%3=2 := by omega
  have hu : u%3=0 ∨ u%3=1 ∨ u%3=2 := by omega
  rcases hm with hm|hm <;> rcases hu with hu|hu|hu <;> omega

/-- Any positive vertex in the zero class modulo three needs a jump of at least five. -/
theorem first_five (ha : 0 < a) (h₀ : a%3=0) (e : Ray u a) : a+5 ≤ u := by
  have := e.1
  have p := nonzero e.2.1 (by omega)
  have d := e.2.2.eq_two_or_odd.resolve_left (by omega)
  omega

theorem Rise.level_five (ha : Rise m a) (hm : 2 < m)
    (h₀ : m%3 ≠ 0) (h₁ : m+3 < a) (d : Drain u m) (hu : u < a+5) :
    u=m ∨ u=a := by
  cases d with
  | stop => exact .inl rfl
  | @cons _ z _ f g =>
    have e := (ray_iff (hm.trans_le ((drains_le g).trans f.lt.le))).mpr f
    have := e.1
    have hz := (ha.modulo h₀ h₁ ha.edge).1
    rcases ha.first_layer hm g (by omega) with h|h
    · have k : Ray _ m := h ▸ e
      have l := ha.least _ k
      have w := ha.modulo h₀ h₁ k
      omega
    · have l := ha.least _ h
      have w := ha.modulo h₀ h₁ h
      have := first_five (by omega) w.1 e
      omega

theorem Rise.level_eight (ha : Rise m a) (hm : 2 < m)
    (h₀ : m%3 ≠ 0) (h₁ : m+3 < a) (d : Drain u m) (hu : u < a+8) :
    u=m ∨ (u=a ∨ u=a+6) ∧ Ray u m ∨ (u=a+5 ∨ u=a+7) ∧ Ray u a := by
  cases d with
  | stop => exact .inl rfl
  | @cons _ z _ f g =>
    have e := (ray_iff (hm.trans_le ((drains_le g).trans f.lt.le))).mpr f
    have := e.1
    have hz := (ha.modulo h₀ h₁ ha.edge).1
    rcases ha.level_five hm h₀ h₁ g (by omega) with h|h
    · have k : Ray _ m := h ▸ e
      have l := ha.least _ k
      have w := ha.modulo h₀ h₁ k
      exact .inr (.inl ⟨by omega,k⟩)
    · have k : Ray _ a := h ▸ e
      have w := first_five (by omega) hz k
      have p := k.2.2.eq_two_or_odd.resolve_left (by omega)
      exact .inr (.inr ⟨by omega,k⟩)

def Table (m a r u : ℕ) : Prop :=
    (r=a ∨ r=a+6) ∧ u=m ∨ (r=a+5 ∨ r=a+7) ∧ u=a ∨
    r=a+8 ∧ u=a+5 ∨ r=a+10 ∧ u=a+7

theorem Rise.table (ha : Rise m a) (hm : 2 < m)
    (h₀ : m%3 ≠ 0) (h₁ : m+3 < a) (e : Ray r u) (d : Drain u m) (hr : r < a+11) :
    Table m a r u := by
  have hz := (ha.modulo h₀ h₁ ha.edge).1
  have := e.1
  have w := ha.level_eight hm h₀ h₁ d (by omega)
  have p := nonzero e.2.1 (by have := drains_le d; omega)
  have q := e.2.2.eq_two_or_odd.resolve_left (by omega)
  unfold Table
  rcases w with h|⟨k,_⟩|⟨k,_⟩
  · subst u
    have l := ha.least _ e
    have w := ha.modulo h₀ h₁ e
    exact .inl ⟨by omega,rfl⟩
  · have b : r-u ≠ 9 := by
      intro he
      have := e.2.2
      rw [he] at this
      norm_num at this
    exact .inr (.inl (by omega))
  · exact .inr (.inr (by omega))

theorem Rise.eleven (ha : Rise m a) (hm : 2 < m) (h₀ : m%3 ≠ 0)
    (h₁ : m+3 < a) (hr : r < a+11) : ¬Both m r := by
  rintro ⟨u,v,e,f,g,d,c⟩
  have b := ha.table hm h₀ h₁ e d hr
  have b' := ha.table hm h₀ h₁ f c hr
  unfold Table at *
  omega

theorem sharp_eleven : Rise 16 21 ∧ Both 16 32 ∧ Split 16 := by
  have ha : Rise 16 (16+5) := by
    apply (rise_offset 16 5).mpr
    refine ⟨by norm_num [Offset],?_⟩
    intro p hp
    interval_cases p <;> norm_num [Offset]
  have b (u : ℕ) (h : Ray u 16) : Drain u 16 :=
    .cons ((ray_iff (by have := h.1; omega)).mp h) (.stop 16)
  refine ⟨ha,⟨21,27,by norm_num [Ray],by norm_num [Ray],by decide,
    b _ (by norm_num [Ray]),b _ (by norm_num [Ray])⟩,?_⟩
  exact (split_iff (by decide)).mpr ⟨3,(ray_iff (by decide)).mp (by norm_num [Ray])⟩

end Xinghan.Hill
