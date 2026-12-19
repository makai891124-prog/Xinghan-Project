import NineBudget
import SplitGate

namespace Xinghan.Nine
open Finset Parity Voltage Mixed
variable {N j : ℕ} {w : ℕ →₀ ℚ}

def pairTest (N j : ℕ) : Prop :=
  ∃ A B : Pattern, apart N A B ∧ 18 ≤ freq N j A ∧ 18 ≤ freq N j B ∧
    18 ≤ freq N j (A ∪ B)

theorem observed (A : Pattern) (hw : allowed N w) :
    freq N j A * readout w A ^ 2 ≤ energy N (activeRows N j) w := by
  let S := (activeRows N j).filter (fun p => lab N p = A)
  have he : freq N j A * readout w A ^ 2 = energy N S w := by
    rw [freq,← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro p hp
    obtain ⟨hl,hA⟩ := mem_filter.mp hp
    change readout w A ^ 2 = residual N w p ^ 2
    rw [raw_value hl hw,hA]
  rw [he]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => sq_nonneg _

theorem three_rows (h : pairTest N j) (hw : allowed N w) :
    2 ≤ energy N (activeRows N j) w := by
  obtain ⟨A,B,h,hu,hv,hz⟩ := h
  have f (D : Pattern) (hf : 18 ≤ freq N j D) :
      18 * (readout w D)^2 ≤ energy N (activeRows N j) w :=
    (mul_le_mul_of_nonneg_right hf (sq_nonneg _)).trans (observed D hw)
  have k := f _ hz
  rw [split_eval hw h] at k
  nlinarith only [f _ hu,f _ hv,k,sq_nonneg (readout w A-readout w B),
    sq_nonneg (3*readout w A+3*readout w B-2)]

variable {ι : Type*}

noncomputable def miss (N j : ℕ) (S : Finset ι) (m : ι → ℝ)
    (axes : ι → Fin 5 → ℕ) (i : Fin 9) :=
  ∑ v ∈ S, if ((samples N j (axes v) i).card:ℤ) < 22 * |sign i| then m v else 0

theorem sampling (S : Finset ι) (m : ι → ℝ) (axes : ι → Fin 5 → ℕ)
    (hm : ∀ v ∈ S, 0 ≤ m v)
    (hf : ∀ v ∈ S, fits N (axes v))
    (h : ∑ i, miss N j S m axes i < ∑ v ∈ S, m v) :
    ∃ x, fits N x ∧ enough N j x := by
  by_contra! hn
  unfold miss at h
  rw [sum_comm] at h
  apply h.not_ge
  refine sum_le_sum fun v hv => ?_
  have hh := hn (axes v) (hf v hv)
  unfold enough at hh
  push Not at hh
  obtain ⟨i,hi⟩ := hh
  apply le_trans _ (single_le_sum (f := fun r : Fin 9 =>
    if ((samples N j (axes v) r).card:ℤ) < 22*|sign r| then m v else 0)
    (fun k _ => by split <;> simp [hm v hv]) (mem_univ i))
  simp [hi]

def proofData (N j : ℕ) : Prop :=
  pairTest N j ∨ ∃ (S : Finset (Fin 5 → ℕ)) (m : (Fin 5 → ℕ) → ℝ),
    (∀ v ∈ S, 0 ≤ m v) ∧ (∀ v ∈ S, fits N v) ∧
    (∑ i, miss N j S m id i < ∑ v ∈ S, m v)

theorem enough_energy (hn : 0 < N) (h : proofData N j) (hw : allowed N w) :
    2 ≤ energy N (activeRows N j) w := by
  rcases h with ht|⟨S,m,hm,hf,hb⟩
  · exact three_rows ht hw
  obtain ⟨x,hx,he⟩ := sampling S m id hm hf hb
  exact cap_energy hn (cap hx he) w hw

theorem frozen (K : ℕ)
    (h : ∀ m : ℕ, 2 < m → K ≤ 2*m → 3^3 < 2*m → 4 ∣ 2*m →
      Real.exp 10 < ((2*m:ℕ):ℝ) → LocalGRH (2*m) → shortFalls m 3 →
      proofData (2*m) 3) : ¬ Prepared := by
  rw [jointReduction]
  intro g
  obtain ⟨m,hm,hk,hn,h4,hsize,hg,hf,hr⟩ := g 3 le_rfl K
  apply (obstruction_iff (2*m) 3 (by omega)).mp _ hr
  exact (complete _ _ (by omega)).mpr fun _ =>
    enough_energy (by omega) (h m hm hk hn h4 hsize hg hf)

end Xinghan.Nine
