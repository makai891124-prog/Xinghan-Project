import ReuseBudget

open Finset
namespace Xinghan.Parity

abbrev Pattern := Finset ℕ

def wave (D A : Pattern) : ℚ := if A ⊆ D then (-1:ℚ)^A.card else 0

/-- Complete-cube cancellation. One missing inclusion moment leaves precisely
one alternating signed disturbance. Empty cells are included here. -/
theorem delta (I D C : Pattern) (hd : D ⊆ I) :
    obs I.powerset (wave D) C = if C = D then (-1:ℚ)^C.card else 0 := by
  have he : (I.powerset.filter (fun A => C ⊆ A)).filter (fun A => A ⊆ D) =
      D.powerset.filter (fun A => C ⊆ A) := by
    ext A
    simp only [mem_filter,mem_powerset]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hd,h.2⟩,h.1⟩⟩
  unfold obs wave
  rw [← sum_filter,he]
  by_cases eq : C = D
  · subst C
    have h : D.powerset.filter (fun A => D ⊆ A) = {D} := by
      ext A
      simp only [mem_filter,mem_powerset,mem_singleton]
      exact ⟨fun a => Subset.antisymm a.1 a.2,by rintro rfl; simp⟩
    simp [h]
  rw [ite_eq_right eq]
  by_cases hsub : C ⊆ D
  · obtain ⟨p,hp,hc⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,eq⟩)
    rw [sum_filter,← insert_erase hp,sum_powerset_insert (notMem_erase p D),← sum_add_distrib]
    refine sum_eq_zero fun A hA => ?_
    have hx : p ∉ A := fun h => notMem_erase p D (mem_powerset.mp hA h)
    have hiff : C ⊆ insert p A ↔ C ⊆ A := by
      refine ⟨fun h a ha => ?_,fun h => h.trans (subset_insert _ _)⟩
      exact (mem_insert.mp (h ha)).resolve_left (by rintro rfl;contradiction)
    by_cases h : C ⊆ A <;> simp [hiff,h,card_insert_of_notMem hx,pow_succ]
  · refine sum_eq_zero fun A hA => ?_
    obtain ⟨ha,hc⟩ := mem_filter.mp hA
    exact (hsub (hc.trans (mem_powerset.mp ha))).elim

def mix (F : Finset Pattern) (t : Pattern → ℚ) (A : Pattern) : ℚ :=
  ∑ D ∈ F, t D * wave D A

theorem mix_obs (I : Pattern) (F : Finset Pattern) (hf : ∀ D ∈ F, D ⊆ I)
    (t : Pattern → ℚ) (C : Pattern) :
    obs I.powerset (mix F t) C = if C ∈ F then t C * (-1:ℚ)^C.card else 0 := by
  unfold obs mix
  rw [sum_comm]
  calc
    _ = ∑ D ∈ F, if C = D then t D * (-1:ℚ)^C.card else 0 := by
      refine sum_congr rfl fun D hD => ?_
      rw [← mul_sum,show (∑ A ∈ I.powerset.filter (fun A => C ⊆ A), wave D A) =
        obs I.powerset (wave D) C from rfl, delta I D C (hf D hD)]
      split <;> simp
    _ = _ := by rw [sum_ite_eq]

theorem mobius (I : Pattern) (y : Pattern → ℚ) (A : Pattern) (ha : A ⊆ I) :
    y A = mix I.powerset (fun D => (-1:ℚ)^D.card * obs I.powerset y D) A := by
  let t := fun D : Pattern => (-1:ℚ)^D.card * obs I.powerset y D
  have h (C : Pattern) (hc : C ⊆ I) : obs I.powerset y C = obs I.powerset (mix I.powerset t) C := by
    rw [mix_obs I _ (fun _ h => mem_powerset.mp h),ite_eq_left (mem_powerset.mpr hc)]
    unfold t
    rcases neg_one_pow_eq_or (R:=ℚ) C.card with h | h <;> rw [h] <;> ring
  exact sparseRecover I I.powerset (by simp) (fun _ h => mem_powerset.mp h) y (mix I.powerset t)
    (h ∅ (empty_subset _)) (fun C hc => h C (mem_powerset.mp (mem_filter.mp hc).1))
    A (mem_powerset.mpr ha)

def lab (N p : ℕ) := small N (N-p)
def freq (N j : ℕ) (A : Pattern) : ℚ :=
  ((activeRows N j).filter (fun p => lab N p = A)).card

theorem inside (N p : ℕ) : lab N p ⊆ primePool N := by
  intro q hq
  obtain ⟨hf,he⟩ := mem_filter.mp hq
  exact univ_mem.mpr ⟨Nat.prime_of_mem_primeFactors hf,he⟩

theorem lump (N j : ℕ) (u : Pattern → ℚ) :
    (∑ p ∈ activeRows N j, u (lab N p)) =
      ∑ A ∈ (primePool N).powerset, freq N j A * u A := by
  have hs : ∀ p ∈ activeRows N j, lab N p ∈ (primePool N).powerset :=
    fun p _ => mem_powerset.mpr (inside N p)
  rw [← sum_fiberwise_of_maps_to' hs u]
  simp [freq]

end Xinghan.Parity

namespace Xinghan.Parity

/-- Nonempty rows are a histogram. Equal rows share the transfer amount
equally. The price of a coefficient is inverse in its multiplicity. -/
def liftCharge (N j : ℕ) (y : Pattern → ℚ) (p : ℕ) : ℚ :=
  y (lab N p) / freq N j (lab N p)

def valid (N j : ℕ) (y : Pattern → ℚ) : Prop :=
  ∀ A ∈ (primePool N).powerset, A ≠ ∅ → freq N j A = 0 → y A = 0

theorem freq_zero (N j : ℕ) : freq N j ∅ = 0 := by
  have h : (activeRows N j).filter (fun p => lab N p = ∅) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    exact (mem_filter.mp h₁).2 h₂
  simp [freq,h]

theorem transfer (N j : ℕ) (y g : Pattern → ℚ) (hy : valid N j y) :
    (∑ p ∈ activeRows N j, liftCharge N j y p * g (lab N p)) =
    ∑ A ∈ (primePool N).powerset.erase ∅, y A * g A := by
  unfold liftCharge
  rw [lump N j (fun A => y A / freq N j A * g A),
    ← add_sum_erase _ _ (show ∅ ∈ (primePool N).powerset by simp),freq_zero,zero_mul,zero_add]
  refine sum_congr rfl fun A ha => ?_
  obtain ⟨hne,ha⟩ := mem_erase.mp ha
  by_cases h : freq N j A = 0
  · rw [hy A ha hne h, h,zero_mul,zero_mul]
  field_simp

theorem power_lift (N j : ℕ) (y : Pattern → ℚ) :
    power N j (liftCharge N j y) =
     ∑ A ∈ (primePool N).powerset.erase ∅, y A ^ 2 / freq N j A := by
  unfold power liftCharge
  rw [lump N j (fun A => (y A / freq N j A)^2),
    ← add_sum_erase _ _ (show ∅ ∈ (primePool N).powerset by simp),freq_zero,zero_mul,zero_add]
  refine sum_congr rfl fun A ha => ?_
  by_cases h : freq N j A = 0
  · simp [h]
  field_simp

def wavesOK (N : ℕ) (F : Finset Pattern) : Prop :=
  ∀ D ∈ F, D ⊆ primePool N ∧ N < (∏ q ∈ D,q)^2

theorem parity_dual (N j : ℕ) (hn : 0 < N) (F : Finset Pattern) (t : Pattern → ℚ)
    (hok : wavesOK N F) (hy : valid N j (mix F t)) :
    admissibleDual N j (liftCharge N j (mix F t)) ∧
    mass N j (liftCharge N j (mix F t)) = -(∑ D ∈ F, t D) := by
  have hm (C : Pattern) (hc : (∏ p ∈ C, p)^2 ≤ N) :
      obs (primePool N).powerset (mix F t) C = 0 := by
    have hcf : C ∉ F := fun h => hc.not_gt (hok C h).2
    rw [mix_obs _ _ (fun D h => (hok D h).1),ite_eq_right hcf]
  constructor
  · rw [← blind_iff N j hn]
    intro C hc
    have hne := (mem_filter.mp (mem_filter.mp hc).1).2.1
    have h := hm C (mem_filter.mp hc).2
    unfold obs at h
    rw [sum_filter,← add_sum_erase _ _ (show ∅ ∈ (primePool N).powerset by simp)] at h
    have hx := transfer N j (mix F t) (pulse C) hy
    rw [show (∑ p ∈ activeRows N j, liftCharge N j (mix F t) p * pulse C (small N (N-p))) =
       ∑ A ∈ (primePool N).powerset.erase ∅, mix F t A * pulse C A from hx]
    simpa [pulse,hne.ne_empty] using h
  · have h := hm ∅ (by simpa using (show 1 ≤ N from hn))
    have hs : obs (primePool N).powerset (mix F t) ∅ =
        ∑ A ∈ (primePool N).powerset, mix F t A := by simp [obs]
    rw [hs,← add_sum_erase _ _ (show ∅ ∈ (primePool N).powerset by simp)] at h
    have e : mix F t ∅ = ∑ D ∈ F,t D := by simp [mix,wave]
    rw [e] at h
    have he := transfer N j (mix F t) (fun _ => 1) hy
    simp only [mul_one] at he
    unfold mass
    rw [he]
    linarith

end Xinghan.Parity

namespace Xinghan.Parity

/-- A matrix-free moment bound. The denominator has every overlap term,
including collisions of different cube faces on one physical row. -/
def loss (N j : ℕ) (F : Finset Pattern) (t : Pattern → ℚ) :=
  ∑ A ∈ (primePool N).powerset.erase ∅, (mix F t A)^2 / freq N j A

theorem overlap_certificate (N j : ℕ) (hn : 0 < N) (F : Finset Pattern) (t : Pattern → ℚ)
    (hok : wavesOK N F) (hy : valid N j (mix F t))
    (w : ℕ →₀ ℚ) (hw : allowed N w) :
    (∑ D ∈ F,t D)^2 ≤ loss N j F t * energy N (activeRows N j) w := by
  obtain ⟨hz,hm⟩ := parity_dual N j hn F t hok hy
  let z := liftCharge N j (mix F t)
  have h := hz w hw
  simp only [mul_sub,mul_one,sum_sub_distrib] at h
  have e : (∑ p ∈ activeRows N j, z p * residual N w p) = -(∑ D ∈ F,t D) :=
    (sub_eq_zero.mp h).trans hm
  have hc := sum_mul_sq_le_sq_mul_sq (activeRows N j) z (residual N w)
  rw [e,neg_sq] at hc
  have hl : loss N j F t = ∑ p ∈ activeRows N j,(z p)^2 := (power_lift N j _).symm
  rw [hl]
  exact hc

def obstruction (N j : ℕ) : Prop :=
  ∃ (F : Finset Pattern) (t : Pattern → ℚ), wavesOK N F ∧ valid N j (mix F t) ∧
    0 < loss N j F t ∧ 2 * loss N j F t ≤ (∑ D ∈ F,t D)^2

theorem excludes (N j : ℕ) (hn : 0 < N) (h : obstruction N j)
    (w : ℕ →₀ ℚ) (hw : allowed N w) : 2 ≤ energy N (activeRows N j) w := by
  obtain ⟨F,t,hok,hy,hp,he⟩ := h
  rw [mul_comm] at he
  exact le_of_mul_le_mul_left (he.trans (overlap_certificate N j hn F t hok hy w hw)) hp

end Xinghan.Parity
