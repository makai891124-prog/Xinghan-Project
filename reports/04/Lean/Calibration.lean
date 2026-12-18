import Integer
import Integral

open MeasureTheory Filter Topology
noncomputable section
namespace Fourth

variable {Ω : Type*} [MeasurableSpace Ω]
def charge (μ : Measure Ω) (q : Ω → Site → Bool) (xs : List Site) : ℝ :=
  ∫ ω, cut (q ω) xs ∂μ

/-- Binary observations and a finite pair price are the only analytical input
beyond pair translation invariance and one ray of positive stable growth. -/
theorem calibration {m : ℕ} (hm : 2 ≤ m) (μ : Measure Ω) (q : Ω → Site → Bool)
    (hi : ∀ x y, Integrable (fun ω => cut (q ω) [x,y]) μ)
    (inv : ∀ x y, charge μ q [x,y] = charge μ q [x-y,0])
    (growth : ∃ v : Site, ∃ c : ℝ, 0 < c ∧
      Tendsto (fun k : ℕ => charge μ q [k • v,0] / k) atTop (𝓝 c)) :
    (∀ᶠ n in atTop, 0 < tree m (charge μ q) n reference) ∧
    ∀ xs : List Site, Tendsto
      (fun n => tree m (charge μ q) n xs / tree m (charge μ q) n reference)
      atTop (𝓝 (hullHalfPerim (xs.map embed))) :=
  integer_limit hm ⟨IsFee.integral μ q hi,inv,growth⟩

theorem finite_price {m : ℕ} (hm : 2 ≤ m) {d : List Site → ℝ}
    (hd : Admissible d) {ι : Type} (s : Finset ι) (locations : ι → List Site)
    (weight : ι → ℝ) :
    Tendsto (fun n => (∑ i ∈ s, tree m d n (locations i) * weight i) /
        tree m d n reference) atTop
      (𝓝 (∑ i ∈ s, hullHalfPerim ((locations i).map embed) * weight i)) := by
  have h := tendsto_finsetSum s (fun i _ =>
    ((integer_limit hm hd).2 (locations i)).mul_const (weight i))
  simpa only [Finset.sum_div, mul_div_right_comm] using h

end Fourth
