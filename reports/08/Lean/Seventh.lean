import Sixth
import Minimax
import FourCycle
import MarkovLimit
import Tilted

open Fourth Filter Topology Sixth Sixth.Response Sixth.Frame Seventh.Turn
noncomputable section
namespace Seventh

/-- Three finite positive coset readings identify a generating frame up to four
choices. Coordinates x are taken in this frame when one evaluates the bill. -/
theorem identification_and_price (T : Op) (a : count (plus T 1) = 2)
    (b : count (minus T 1) = 2) (c : count (plus T 2) = 5)
    (m : ℕ) (p q : ℝ) (hp : 0 ≤ p) (hP : p < 1) (hq : 0 ≤ q) (hQ : q < 1)
    (hm : 2 ≤ m) (hr : 0 < p+q) :
    let s := paths m p q hp hP.le hq hQ.le
    ∃ u, Generates T u ∧ (∀ v, index T v = 1 ↔ v = u ∨ v = T u ∨ v = -u ∨ v = -T u) ∧
      ∀ d, Admissible d → ∀ x : Site,
        Tendsto (fun n => (s n).bill d [x,0] / (s n).bill d reference) atTop
          (𝓝 (Real.sqrt (index T (inChart T u x) : ℝ))) := by
  have hsq := (three_counts T).mpr ⟨a,b,c⟩
  have hJ (x : Site) : T (T x) = -x := by
    change (T^2) x = _
    rw [hsq]
    rfl
  obtain ⟨u,hg,hU,_⟩ := intrinsic_cross T hJ
  have hs := (markov_modes m p q hp hP.le hq hQ.le).mpr ⟨hm,hP,hQ,hr⟩
  exact ⟨u,hg,hU,fun _ ha x =>
    intrinsic_limit T hJ u ((generate_iff T u).mp hg) hs ha x⟩

end Seventh
