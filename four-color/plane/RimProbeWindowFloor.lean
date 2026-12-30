import RimProbeWindowSwap

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {b : Bool} {w : I → Hue} {s : Bool → ℤ}
variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T : Tables V} {f : V → Hue}

variable {a d m : I} {L : I → Prop} {p : I → Bool}

variable [Fintype I] [Fintype V]

/-- A linear inequality on actual boundary counts. A negative row must be
    compensated by every possible partner, not merely by an average. -/
theorem window_floor (z : diskOrderOn E u) (m : Flexible E T) (b : Bool)
    (lo : ∀ w, a ≤ w) (hi : ∀ w, w ≤ d) (price : (I → Hue) → ℤ)
    (turn : ∀ f ∈ T, price (f ∘ u) < 0 → twoTurns (lane b ∘ f ∘ u))
    (pair : ∀ f ∈ T, ∀ U, InnerWindow (lane b ∘ f ∘ u) a d U →
      0 ≤ price (f ∘ u) + price (untilAt b (· ∈ U) (f ∘ u))) :
    0 ≤ ∑ f ∈ T, price (f ∘ u) := by
  rw [← Finset.sum_fiberwise T (fun f => lane b ∘ f) (fun f => price (f ∘ u))]
  apply Finset.sum_nonneg
  intro p _
  refine le_trans (b := ∑ f ∈ subtable b T p, price (f ∘ u)) ?_ (le_of_eq ?eq)
  case eq =>
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext
    simp [subtable]
  by_cases k : ∃ f ∈ subtable b T p, price (f ∘ u) < 0
  · obtain ⟨f,v,o⟩ := k
    have here : ∀ i ∈ subtable b T p, i ∈ T ∧ lane b ∘ i = p := by
      intro i h
      simpa only [subtable,Finset.mem_filter] using h
    obtain ⟨x,y⟩ := here _ v
    have q := by_lane z m b p
    obtain ⟨U,g,t⟩ := one_window q lo hi v (turn _ x o)
    have e : 0 ≤ ∑ j ∈ subtable b T p,
        (price (j ∘ u) + price (untilAt b (· ∈ U) (j ∘ u))) := by
      apply Finset.sum_nonneg
      intro j l
      obtain ⟨c,h⟩ := here _ l
      have r : lane b ∘ j ∘ u = lane b ∘ f ∘ u := congrArg (· ∘ u) (h.trans y.symm)
      exact pair j c U (r.symm ▸ g)
    rw [Finset.sum_add_distrib,inner_swap_sum q t price] at e
    exact le_of_not_gt fun neg => not_lt_of_ge e (add_neg neg neg)
  exact Finset.sum_nonneg fun j h => le_of_not_gt fun v => k ⟨j,h,v⟩

end Frontier

end Xinghan.Plane
