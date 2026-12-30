import RimProbeTwistTurn

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I : Type} [LinearOrder I] {i j k l : I} {P : I → I → Prop}
variable {b : Bool} {w : I → Hue} {s : Bool → ℤ}
variable {u : I → V} {E : Finset (V × V)} {A : V → V → Prop}
variable {T : Tables V} {f : V → Hue}

omit [LinearOrder I] in
lemma request_weight (b : Bool) (s : Bool → ℤ) (u : I → V) (T : Tables V)
    (w : I → Hue) (i : I) (D : I → Prop) :
    (∑ f ∈ T, requestAt b s u w i D f) =
      s (lane b (w i)) * weightAt u T (untilAt b D w) := by
  rw [weight_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [requestAt,undo_read]
  by_cases q : f ∘ u = untilAt b D w
  · have e := congrFun q i
    change f (u i) = untilAt b D w i at e
    rw [ite_eq_left q,ite_eq_left q,mul_one,e]
    unfold untilAt
    split <;> simp [lane_invert]
  rw [ite_eq_right q,ite_eq_right q,mul_zero]

variable [Fintype I]

theorem batch_request (z : Batch b A u (live I) T) (s : Bool → ℤ) (w : I → Hue) :
    (∑ i, ∑ f ∈ T, requestAt b s u w i (· ≤ i) f) =
      ∑ i, ∑ f ∈ T, requestAt b s u w i (· < i) f :=
  Finset.sum_equiv (visits z.disk) (fun _ => by simp)
    (fun i _ => request_turn z (turn_visits z.disk i) s w)

variable [Fintype V]

theorem all_requests (z : diskOrderOn E u) (m : Flexible E T) (b : Bool)
    (s : Bool → ℤ) (w : I → Hue) :
    (∑ i, ∑ f ∈ T, requestAt b s u w i (· ≤ i) f) =
      ∑ i, ∑ f ∈ T, requestAt b s u w i (· < i) f := by
  have total (D : I → I → Prop) :
      (∑ p, ∑ i, ∑ f ∈ subtable b T p, requestAt b s u w i (D i) f) =
        ∑ i, ∑ f ∈ T, requestAt b s u w i (D i) f := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    unfold subtable
    refine Eq.trans ?_ (Finset.sum_fiberwise T (fun f => lane b ∘ f)
      (requestAt b s u w i (D i)))
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext
    simp
  rw [← total (fun i k => k ≤ i),← total (fun i k => k < i)]
  exact Finset.sum_congr rfl (fun p _ => batch_request (by_lane z m b p) s w)

/-- No edge along the boundary and no properness of the target word are required.
    Only noncrossing for the component partitions and closure under exchanges enter. -/
theorem prefix_conservation (z : diskOrderOn E u) (m : Flexible E T) (b : Bool)
    (s : Bool → ℤ) (w : I → Hue) :
    (∑ i, s (lane b (w i)) * weightAt u T (untilAt b (· ≤ i) w)) =
      ∑ i, s (lane b (w i)) * weightAt u T (untilAt b (· < i) w) := by
  simpa only [request_weight] using all_requests z m b s w

end Frontier

end Xinghan.Plane
