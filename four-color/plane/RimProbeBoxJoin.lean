import RimProbeBoxForm

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {K : Type} [CommRing K]
variable {b : Hue ≃ K}

variable {I : Type} [Fintype I]

lemma Box2.left_total (A : I → Box2 K) (M : Box2 K) :
    (total A).times M = total (fun i => (A i).times M) := by
  simp only [total,times,Finset.sum_add_distrib,←Finset.sum_mul]

lemma Box2.right_total (M : Box2 K) (A : I → Box2 K) :
    M.times (total A) = total (fun i => M.times (A i)) := by
  simp only [total,times,Finset.sum_add_distrib,←Finset.mul_sum]

lemma Box2.trace_total (A : I → Box2 K) :
    (total A).trace = ∑ i, (A i).trace := by
  simp only [trace,total,Finset.sum_add_distrib]

theorem Box2.loop_total (A B C D E : I → Box2 K) :
    loop (total A) (total B) (total C) (total D) (total E) =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, loop (A i) (B j) (C k) (D l) (E m) := by
  unfold loop
  rw [left_total,left_total,left_total,left_total,trace_total]
  apply Finset.sum_congr rfl
  intro i _
  rw [right_total _ B,left_total,left_total,left_total,trace_total]
  apply Finset.sum_congr rfl
  intro j _
  rw [right_total _ C,left_total,left_total,trace_total]
  apply Finset.sum_congr rfl
  intro k _
  rw [right_total _ D,left_total,trace_total]
  apply Finset.sum_congr rfl
  intro l _
  rw [right_total _ E,trace_total]
end Frontier

end Xinghan.Plane
