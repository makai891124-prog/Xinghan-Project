import Angle
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Topology Fourth
noncomputable section
namespace Fifth

structure Plan where
  m : ℕ → ℕ
  p : ℕ → ℝ
  lo : ∀ j, 0 ≤ p j
  hi : ∀ j, p j ≤ 1

theorem step_ne (m : ℕ) : step m ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp [step] at this

def dir (m : ℕ) : Circle := unitDir (step m) (step_ne m)
def energy (s : Plan) (j : ℕ) : ℝ :=
  if 2 ≤ s.m j then s.p j * (1 - s.p j) / (s.m j : ℝ)^2 else 0
def Diverges (s : Plan) : Prop := ¬ Summable (energy s)
def factor (s : Plan) (k j : ℕ) : ℂ :=
  (s.p j : ℂ) * (dir (s.m j) : ℂ)^k + (1 - (s.p j : ℂ)) * (↑((dir (s.m j))⁻¹) : ℂ)^k
def coeff (s : Plan) (k n : ℕ) : ℂ := ∏ j ∈ Finset.range n, factor s k j
def Dies (s : Plan) (k : ℕ) : Prop := Tendsto (fun n => coeff s k n) atTop (𝓝 0)
def avg (s : Plan) (f : Circle → ℝ) : ℕ → Circle → ℝ
  | 0, z => f z
  | n+1, z => s.p n * avg s f n (z * dir (s.m n)) +
      (1 - s.p n) * avg s f n (z * (dir (s.m n))⁻¹)
def taxi (z : Circle) : ℝ := |(z:ℂ).re| + |(z:ℂ).im|

end Fifth
