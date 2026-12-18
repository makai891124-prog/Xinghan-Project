import Response
import Intrinsic

open Fourth Filter Topology
noncomputable section
namespace Sixth

open Response Sixth.Frame

/-- From an integral response matrix (positive denominators cleared)
to a generating frame and its intrinsic limiting two-site price. -/
theorem response_to_calibration {B : Op} (h : center B ≠ 0)
    (hd : Response.det (center B) = (content (center B))^2)
    {s : ℕ → Batch} (hs : EvenDies s) :
    let J := primitive (center B)
    (∀ x, J (J x) = -x) ∧
    ∃ u, Generates J u ∧ (∀ v, index J v = 1 ↔ v = u ∨ v = J u ∨ v = -u ∨ v = -J u) ∧
      ∀ d, Admissible d → ∀ x : Site,
        Tendsto (fun n => (s n).bill d [x,0] / (s n).bill d reference) atTop
          (𝓝 (Real.sqrt (index J (inChart J u x) : ℝ))) := by
  let J := primitive (center B)
  have hsq : J ^ 2 = -1 := (primitive_iff h).mpr hd
  rw [pow_two] at hsq
  have hJ (x : Site) : J (J x) = -x := by
    change (J * J) x = _
    rw [hsq]
    rfl
  obtain ⟨u,hg,hU,_⟩ := intrinsic_cross J hJ
  exact ⟨hJ,u,hg,hU,fun _ ha x =>
    intrinsic_limit J hJ u ((generate_iff J u).mp hg) hs ha x⟩

end Sixth
