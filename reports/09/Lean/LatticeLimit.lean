import FreePaths
import ObliqueSuff
import ObliqueProbe
import EdgeMode

/-! Report 7, sections 29–31. The initial sign is fair and the subscript
is the number of transitions following that initial sign. -/
open Fourth Filter Topology Seventh.Hex
noncomputable section
namespace Eighth

theorem history_iff {A : Chart} {u : Site} {s : ℕ → Batch} (hu : u ≠ 0)
    (fit : Fits A s) (hs : Tendsto (fun n => (s n).scale) atTop atTop) :
    AllBinary A u s ↔ EvenDies s :=
  ⟨binary_modes hu fit, fun h => binary_of_universal (chart_suffices hu fit hs h)⟩

theorem separate_sq {x y : ℂ} :
    (∀ k : ℕ, 0 < k → (phase x ^ 2)^k ≠ (phase y ^ 2)^k) ↔ Separate x y := by
  constructor
  · intro h k hk hh
    apply h k hk
    rw [← pow_mul,← pow_mul,mul_comm, pow_mul,pow_mul,hh]
  · intro h k hk
    rw [← pow_mul,← pow_mul]
    exact h _ (by omega)

variable (x y : ℂ) (hx : 1 < ‖x‖) (hy : 1 < ‖y‖)
  (p q : ℝ) (hp : 0 ≤ p) (hP : p ≤ 1) (hq : 0 ≤ q) (hQ : q ≤ 1)

theorem path_modes :
    EvenDies (paths x y hx hy p q hp hP hq hQ) ↔ Separate x y ∧ Good p q ‖x‖ ‖y‖ := by
  have hr := zero_lt_one.trans hx
  have hs := zero_lt_one.trans hy
  have e : EvenDies (paths x y hx hy p q hp hP hq hQ) ↔
      PaidModes p q ‖x‖ ‖y‖ (phase x ^ 2) (phase y ^ 2) := by
    simp only [EvenDies,PaidModes,paths_coeff,pow_mul]
  rw [e,paid_iff hp hP hq hQ hr hs
    (by simp [phase_norm (norm_pos_iff.mp hr)]) (by simp [phase_norm (norm_pos_iff.mp hs)]),separate_sq]

variable (A : Chart) (u : Site) (hu : u ≠ 0) (kx : Keeps A x) (ky : Keeps A y)

include kx ky in
theorem path_fits : Fits A (paths x y hx hy p q hp hP hq hQ) :=
  paths_preserve x y hx hy p q hp hP hq hQ kx ky (fun _ _ => keeps_mul A)

/- Exact equivalence for all binary integral fees, every nonzero
reference and every fixed finite list. Both absorbing cases are included. -/
include hu kx ky in
theorem lattice_limit :
    AllBinary A u (paths x y hx hy p q hp hP hq hQ) ↔
      Separate x y ∧ Good p q ‖x‖ ‖y‖ := by
  exact (history_iff hu (path_fits x y hx hy p q hp hP hq hQ A kx ky)
    (paths_scale x y hx hy p q hp hP hq hQ)).trans (path_modes x y hx hy p q hp hP hq hQ)

include hu kx ky in
theorem lattice_closure :
    Universal A u (paths x y hx hy p q hp hP hq hQ) ↔
      Separate x y ∧ Good p q ‖x‖ ‖y‖ := by
  rw [← path_modes x y hx hy p q hp hP hq hQ]
  have fit := path_fits x y hx hy p q hp hP hq hQ A kx ky
  exact ⟨fun h => binary_modes hu fit (binary_of_universal h),
    chart_suffices hu fit (paths_scale x y hx hy p q hp hP hq hQ)⟩

end Eighth
