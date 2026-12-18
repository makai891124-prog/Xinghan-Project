import PositiveVector
import WeightedDecay
import HexPhase

open Filter Topology
noncomputable section
namespace Seventh

theorem tilted_mix {p q r s : ℝ} {z w : ℂ}
    (hp : 0 ≤ p) (hP : p < 1) (hq : 0 ≤ q) (hQ : q < 1) (hs : 0 < p + q)
    (hr : 0 < r) (ht : 0 < s) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hne : z ≠ w) :
    Tendsto (fun n => signal p q ((r:ℂ)*z) ((s:ℂ)*w) n /
      signal p q (r:ℂ) (s:ℂ) n) atTop (𝓝 0) := by
  obtain ⟨L,a,b,hL,ha,hb,e,f⟩ := growth_vector hp hP hq hQ hr ht
  exact weighted_decay hp hP hq hQ hs hr ht hL ha hb e f hz hw hne

namespace Hex

def Paid (p q : ℝ) (x y : ℂ) : Prop :=
  ∀ k : ℕ, 0 < k → Tendsto (fun n =>
    signal p q ((‖x‖:ℂ)*phase x ^ k) ((‖y‖:ℂ)*phase y ^ k) n /
      signal p q (‖x‖:ℂ) (‖y‖:ℂ) n) atTop (𝓝 0)

theorem paid_hex {p q : ℝ} (hp : 0 ≤ p) (hP : p < 1) (hq : 0 ≤ q) (hQ : q < 1)
    (hs : 0 < p + q) : Paid p q α β ∧ Paid p q α γ ∧ Paid p q δ η := by
  have h {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : Separate x y) : Paid p q x y := by
    intro k hk
    exact tilted_mix hp hP hq hQ hs (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
      (by rw [norm_pow,phase_norm hx,one_pow]) (by rw [norm_pow,phase_norm hy,one_pow]) (hxy k hk)
  obtain ⟨a,b,c,d,e⟩ := nonzero
  obtain ⟨u,v,w⟩ := hex_separation
  exact ⟨h a b u,h a c v,h d e w⟩

end Hex
end Seventh
