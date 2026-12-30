import BandReturn

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


variable {I : Type} [Fintype I] [LinearOrder I] {P Q : I → I → Prop} {i j k l : I}
variable {u : I → V} {b : I → Bool} {A : V → V → Prop}
variable {f : V → Hue} {T : Tables V} {H E : Finset (V × V)}

/-- The integer to be attached to a single boundary row. -/
def arcKernel (w : I → Hue) : ℤ :=
  ∑ B : I → Bool, ∑ F : I → Bool,
    markWeight B F * diskRead (incidenceGrid B F) id w

lemma kernel_expand (u : I → V) (T : Tables V) :
    (∑ f ∈ T, arcKernel (f ∘ u)) = weightedMoments u T := by
  simp only [arcKernel,weightedMoments,diskMoment,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B _
  rw [Finset.sum_comm]
  rfl

variable [Fintype V]

theorem kernel_total (z : diskOrderOn E u) :
    (∑ f ∈ validRows E, arcKernel (f ∘ u)) = ((validRows E).card : ℤ) :=
  (kernel_expand _ _).trans (count_by_marks z)

/-- Exact reconstruction of the full count from rows whose first-bit
    component joins the boundary endpoints. The coefficients can be negative. -/
theorem kernel_linked (z : diskOrderOn E u) (e : followsRim E u)
    (first : ∀ k, i ≤ k) (last : ∀ k, k ≤ j) :
    (∑ f ∈ linkedRows E (u i) (u j), arcKernel (f ∘ u)) = ((validRows E).card : ℤ) := by
  rw [kernel_expand,←count_by_marks z]
  apply Finset.sum_congr rfl
  intro B _
  apply Finset.sum_congr rfl
  intro F _
  by_cases m : markWeight B F = 0
  · simp [m]
  have a : bindsEnds (incidenceGrid B F) i j :=
    fun _ r h t => grid_connection r m h t first last
  rw [moment_when_bound z e a]

end Xinghan.Plane
