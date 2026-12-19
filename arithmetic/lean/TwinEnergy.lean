import TwinCore

namespace Xinghan.TwinGate
open PrimeStep PeakDescent Orbit Absorb Code GapLift Finset
open scoped Classical
variable {Y k r m q : ℕ} {S A : Finset ℕ} {θ : ℝ}

/-- No split in the open central radius r/6. -/
def Outer (r : ℕ) : Prop := 2 < r ∧ ∀ y, Fall r y → r ≤ 6*y

noncomputable def candidate (Y : ℕ) := ((Icc Y (2*Y)) ×ˢ (Icc 3 (10*Y))).filter
  (fun p => p.2 ≤ 5*p.1 ∧ Shift p.1 p.2)

def apex (p : ℕ × ℕ) := p.1+p.2

noncomputable def closed (Y : ℕ) :=
  (candidate Y).filter fun p => Locked p.1

theorem band {p : ℕ × ℕ} (h : p ∈ candidate Y) :
    Y ≤ apex p ∧ apex p ≤ 12*Y ∧ apex p ≤ 6*p.1 ∧ Fall (apex p) p.1 := by
  obtain ⟨e,a,b⟩ := mem_filter.mp h
  obtain ⟨l,u⟩ := mem_Icc.mp (mem_product.mp e).1
  unfold apex
  exact ⟨by omega,by omega,by omega,shift_edge b⟩

theorem inject (Y : ℕ) : Set.InjOn apex (closed Y) := by
  intro p a t b u
  obtain ⟨i,l⟩ := mem_filter.mp a
  obtain ⟨j,h⟩ := mem_filter.mp b
  obtain ⟨_,_,w,f⟩ := band i
  obtain ⟨_,_,v,g⟩ := band j
  rw [u] at w f
  have e := private_parent l w f h v g
  unfold apex at u
  exact Prod.ext e (by omega)

theorem restricted {p : ℕ × ℕ} (h : p ∈ closed Y) : Outer (apex p) := by
  obtain ⟨i,l⟩ := mem_filter.mp h
  obtain ⟨_,_,w,f⟩ := band i
  exact ⟨l.1.trans f.lt,fun y g => w.trans (Nat.mul_le_mul_left 6 (minimal l w f g))⟩

noncomputable def thinPeaks (Y : ℕ) := (Icc Y (12*Y)).filter Outer

theorem total (Y : ℕ) : (closed Y).card ≤ (thinPeaks Y).card := by
  rw [←card_image_of_injOn (inject Y)]
  apply card_le_card
  intro x hx
  obtain ⟨p,h,rfl⟩ := mem_image.mp hx
  obtain ⟨a,b,_⟩ := band (mem_filter.mp h).1
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨a,b⟩,restricted h⟩

/-- Analytic input at one scale, with fixed multiplicative constants absorbed. -/
def PeakEnergy (k Y : ℕ) (θ : ℝ) : Prop :=
  ∀ S ⊆ thinPeaks Y, (S.card:ℝ)^(2*k) ≤ (Code.energy k S:ℝ)*(Y:ℝ)^θ

theorem total_energy (h : PeakEnergy k Y θ) {P : Finset (ℕ × ℕ)}
    (a : P ⊆ closed Y) :
    (P.card:ℝ)^(2*k) ≤ (Code.energy k (P.image apex):ℝ)*(Y:ℝ)^θ := by
  rw [←card_image_of_injOn ((inject Y).mono a)]
  apply h
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨l,u,_⟩ := band (mem_filter.mp (a hp)).1
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨l,u⟩,restricted (a hp)⟩

theorem independent (h : PeakEnergy k Y θ) (b : S ⊆ thinPeaks Y)
    (a : Separated k S) (hk : 0 < k) :
    (S.card:ℝ)^k ≤ (k.factorial:ℝ)*(Y:ℝ)^θ := by
  by_cases n : S.card=0
  · simp only [n,Nat.cast_zero,zero_pow hk.ne']
    positivity
  have p : (0:ℝ) < S.card := by exact_mod_cast Nat.pos_of_ne_zero n
  have e := h S b
  rw [two_mul,pow_add] at e
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < (S.card:ℝ)^k)
  refine e.trans ?_
  have t : (Code.energy k S:ℝ) ≤ (k.factorial:ℝ)*(S.card:ℝ)^k := by exact_mod_cast energy_bound a
  exact (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (Y:ℝ)^θ)).trans (by apply le_of_eq; ring)

theorem productive (h : PeakEnergy k Y θ) (hk : 0 < k)
    (a : Separated k S) (hy : S ⊆ Icc Y (12*Y)) :
    (((S.filter Outer).card):ℝ)^k ≤ (k.factorial:ℝ)*(Y:ℝ)^θ := by
  have f : S.filter Outer ⊆ S := filter_subset _ _
  exact independent h (filter_subset_filter _ hy)
    (fun u v hu hv => a u v (fun i => f (hu i)) (fun i => f (hv i))) hk

theorem shortcut (h : PeakEnergy k Y θ) (hk : 0 < k)
    (a : Separated k S) (hy : S ⊆ Icc Y (12*Y))
    (b : (k.factorial:ℝ)*(Y:ℝ)^θ < (S.card:ℝ)^k)
    (m : ℕ) (hm : 2 < m)
    (e : ∀ r ∈ S, r ≤ 6*m ∧ Fall r m) : Bypass m := by
  by_contra c
  apply b.not_ge
  apply independent h _ a hk
  intro r hr
  obtain ⟨u,f⟩ := e r hr
  exact mem_filter.mpr ⟨hy hr,hm.trans f.lt,fun y g =>
    u.trans (Nat.mul_le_mul_left 6 (minimal ⟨hm,c⟩ u f g))⟩

end Xinghan.TwinGate

