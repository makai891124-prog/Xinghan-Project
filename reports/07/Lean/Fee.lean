import Mathlib.Analysis.Complex.Basic

open Filter Topology
noncomputable section
namespace Fourth
open scoped Classical

def cut {X : Type} (q : X → Bool) (xs : List X) : ℝ :=
  if ∃ x ∈ xs, ∃ y ∈ xs, q x ≠ q y then 1 else 0

inductive IsFee {X : Type} : (List X → ℝ) → Prop
| atom (q : X → Bool) : IsFee (cut q)
| zero : IsFee (fun _ => 0)
| add {f g} (hf : IsFee f) (hg : IsFee g) : IsFee (fun l => f l + g l)
| scale {f} (r : ℝ) (hr : 0 ≤ r) (hf : IsFee f) : IsFee (fun l => r * f l)
| lim {f : ℕ → List X → ℝ} {g : List X → ℝ} (hf : ∀ n, IsFee (f n))
    (ht : ∀ l, Tendsto (fun n => f n l) atTop (𝓝 (g l))) : IsFee g

end Fourth
