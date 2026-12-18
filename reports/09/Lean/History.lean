import Fifth
open Fourth Filter Topology
noncomputable section
namespace Sixth

structure Batch where
  size : ℕ
  v : Fin size → ℂ
  grid : ∀ i, Grid (v i)
  nz : ∀ i, v i ≠ 0
  w : Fin size → ℝ
  nn : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1

namespace Batch
variable (b : Batch)
def scale : ℝ := ∑ i, b.w i * ‖b.v i‖
def u (i : Fin b.size) : Circle := unitDir (b.v i) (b.nz i)
def q (i : Fin b.size) : ℝ := b.w i * ‖b.v i‖ / b.scale
def avg (f : Circle → ℝ) (z : Circle) : ℝ := ∑ i, b.q i * f (z * b.u i)
def coeff (k : ℕ) : ℂ := ∑ i, (b.q i : ℂ) * (b.u i : ℂ)^k
def bill (d : List Site → ℝ) (xs : List Site) : ℝ :=
  ∑ i, b.w i * d (xs.map (fun x => readSite (b.v i * embed x)))

theorem scale_pos : 0 < b.scale := by
  unfold scale
  have ex : ∃ i, 0 < b.w i := by
    by_contra! h
    have hh := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
    rw [b.mass] at hh
    norm_num at hh
  obtain ⟨i,hi⟩ := ex
  exact Finset.sum_pos' (fun j _ => mul_nonneg (b.nn j) (norm_nonneg _))
    ⟨i,Finset.mem_univ _,mul_pos hi (norm_pos_iff.mpr (b.nz i))⟩

theorem q_nn (i : Fin b.size) : 0 ≤ b.q i :=
  div_nonneg (mul_nonneg (b.nn i) (norm_nonneg _)) b.scale_pos.le

theorem q_sum : ∑ i, b.q i = 1 := by
  simp only [q, ← Finset.sum_div]
  exact div_self b.scale_pos.ne'

end Batch

def probe (z : Circle) : ℝ := |(z : ℂ).re| + 2 * |(z : ℂ).im|
def EvenDies (s : ℕ → Batch) : Prop :=
  ∀ k : ℕ, 0 < k → Tendsto (fun n => (s n).coeff (2*k)) atTop (𝓝 0)
def Mixes (s : ℕ → Batch) : Prop :=
  ∀ f : Circle → ℝ, Continuous f → (∀ z, 0 ≤ f z) → (∃ z, 0 < f z) →
    (∀ z, f (-z) = f z) →
    ∃ c : ℝ, 0 < c ∧ ∀ z : Circle, Tendsto (fun n => (s n).avg f z) atTop (𝓝 c)
def Calibrates (s : ℕ → Batch) (d : List Site → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < (s n).bill d reference) ∧
  ∀ xs, Tendsto (fun n => (s n).bill d xs / (s n).bill d reference)
    atTop (𝓝 (hullHalfPerim (xs.map embed)))
def Universal (s : ℕ → Batch) : Prop :=
  ∀ d : List Site → ℝ, Admissible d → Calibrates s d
def Pairs (s : ℕ → Batch) (d : List Site → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < (s n).bill d reference) ∧
  ∀ x : Site, Tendsto (fun n => (s n).bill d [x,0] / (s n).bill d reference)
    atTop (𝓝 ‖embed x‖)

end Sixth
