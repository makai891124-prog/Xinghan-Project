import SpinShort

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

open Classical
variable {V D : Type} {R : V → V → Prop} {G : Hypermap D} {k : D → V}


namespace Spin

variable {a b c d i x y : V} {T : Tables V} {f g : V → Hue}


variable [Fintype V]

theorem dark_only {I : Type} [Fintype I] [LinearOrder I] {j k : I} {u : I → V}
    (z : RimArc R u) (m : Flexible (allEdges R) T) (first : ∀ r, j ≤ r) (last : ∀ r, r ≤ k) :
    (∑ f ∈ T.filter (dark R (u j) (u k)), weight (f ∘ u)) = (T.card : ℚ) := by
  rw [←only_linked (rim_disk z) m (fun _ _ e => via_all.mpr (z.edge e)) first last]
  apply Finset.sum_subset
  · intro f t
    obtain ⟨g,h⟩ := Finset.mem_filter.mp t
    exact Finset.mem_filter.mpr ⟨g,h.1⟩
  intro f t s
  obtain ⟨g,h⟩ := Finset.mem_filter.mp t
  have v : ((f ∘ u) j).1 = true :=
    Bool.eq_true_of_not_eq_false (fun p => s (Finset.mem_filter.mpr ⟨g,h,p⟩))
  exact start_zero v (traceList I) (Finset.sortedLT_sort _).pairwise
    (by simp [traceList]) (live I) trivial (fun _ e => (not_lt_of_ge (first _) e).elim) (unitAt 0)

def sCount (R : V → V → Prop) (T : Tables V) (a b : V) :=
  ((T.filter (dark R a b)).filter (fun f => f a = f b)).card

def dCount (R : V → V → Prop) (T : Tables V) (a b : V) :=
  ((T.filter (dark R a b)).filter (fun f => f a ≠ f b)).card

theorem tariff (x y : ℚ) :
    (∑ f ∈ T.filter (dark R a b), if f a = f b then x else y) =
    sCount R T a b * x + dCount R T a b * y := by
  let U := T.filter (dark R a b)
  rw [←Finset.sum_filter_add_sum_filter_not U (fun f => f a = f b)]
  congr 1
  · rw [sCount,←nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl fun _ h => ite_eq_left (Finset.mem_filter.mp h).2
  · rw [dCount,←nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl fun _ h => ite_eq_right (Finset.mem_filter.mp h).2

end Spin

end Xinghan.Plane
