import Moments
import ProbeFourier
import HistoryGate
import HistorySuff
import Escape

/-! The complete correlated-history criterion. No independence, consistency
across rows, uniform bound on the number of histories or lower bound on their
individual probabilities is required. -/

open Fourth Filter Topology MeasureTheory
noncomputable section
namespace Sixth

def AllBinary (s : ℕ → Batch) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (q : Ω → Site → Bool),
    (∀ x y, Integrable (fun ω => cut (q ω) [x,y]) μ) →
    (∀ x y, charge μ q [x,y] = charge μ q [x-y,0]) →
    (∃ v : Site, ∃ c : ℝ, 0 < c ∧
      Tendsto (fun k : ℕ => charge μ q [k • v,0] / k) atTop (𝓝 c)) →
    Calibrates s (charge μ q)

variable {s : ℕ → Batch}

theorem binary_of_universal (h : Universal s) : AllBinary s :=
  fun μ q hi ht hp => h _ ⟨IsFee.integral μ q hi,ht,hp⟩

theorem gate_of_binary (h : AllBinary s) : Pairs s gateFee := by
  have hh : Calibrates s gateFee :=
    h Measure.count gateTests gate_integrable gate_ok.inv gate_ok.growth
  refine ⟨hh.1,fun x => ?_⟩
  simpa only [List.map_cons,List.map_nil,emb0,Fifth.half_pair,dist_zero_right]
    using hh.2 [x,0]

theorem even_of_pairs (h : Pairs s gateFee) : EvenDies s := by
  intro k hk
  exact recover_moment (2*k) (gate_circle h) (by omega) (probe_fourier_ne k)

theorem pair_criterion (s : ℕ → Batch) : Pairs s gateFee ↔
    Tendsto (fun n => (s n).scale) atTop atTop ∧ EvenDies s := by
  refine ⟨fun h => ⟨gate_growth h,even_of_pairs h⟩,fun h => ?_⟩
  exact gate_of_binary (binary_of_universal (history_suffices h.1 (even_mixes h.2)))

/-- Both directions of Theorem 7 of the fifth report. -/
theorem history_limit (s : ℕ → Batch) : AllBinary s ↔
    Tendsto (fun n => (s n).scale) atTop atTop ∧ EvenDies s := by
  exact ⟨fun h => (pair_criterion s).mp (gate_of_binary h),
    fun h => binary_of_universal (history_suffices h.1 (even_mixes h.2))⟩

/-- Sharpened version. For nonzero Gaussian lattice multipliers the scale
condition is automatic. -/
theorem history_exact (s : ℕ → Batch) : AllBinary s ↔ EvenDies s :=
  (history_limit s).trans ⟨And.right,fun h => ⟨scale_of_even h,h⟩⟩

theorem history_closure (s : ℕ → Batch) : Universal s ↔ EvenDies s :=
  ⟨fun h => (history_exact s).mp (binary_of_universal h),
    fun h => history_suffices (scale_of_even h) (even_mixes h)⟩

theorem single_meter (s : ℕ → Batch) : AllBinary s ↔ Pairs s gateFee :=
  (history_limit s).trans (pair_criterion s).symm

theorem failed_pair (h : ¬ EvenDies s) :
    ¬ ∀ x : Site, Tendsto (fun n => (s n).bill gateFee [x,0] /
                            (s n).bill gateFee reference) atTop (𝓝 ‖embed x‖) := by
  intro ha
  apply h
  refine even_of_pairs ⟨Eventually.of_forall (fun n => ?_),ha⟩
  rw [gate_ref]
  have hn : 0 ≤ (s n).avg probe 1 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg ((s n).q_nn i) (by unfold probe; positivity))
  have hp := (s n).scale_pos
  positivity

end Sixth
