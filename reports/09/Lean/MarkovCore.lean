import HistoryLimit
open Filter Topology
noncomputable section
namespace Seventh

/-- Each row starts with the specified sign and includes its multiplier.
The parameter n counts transitions after the first sign. -/
def update (p q : ℝ) (z w : ℂ) (x : ℂ × ℂ) : ℂ × ℂ :=
  (z * ((p : ℂ) * x.1 + (1 - (p : ℂ)) * x.2),
   w * ((1 - (q : ℂ)) * x.1 + (q : ℂ) * x.2))

def walk (p q : ℝ) (z w : ℂ) : ℕ → ℂ × ℂ
  | 0 => (z,w)
  | n+1 => update p q z w (walk p q z w n)

def signal (p q : ℝ) (z w : ℂ) (n : ℕ) : ℂ :=
  ((walk p q z w n).1 + (walk p q z w n).2) / 2

end Seventh
