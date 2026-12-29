import FifteenCensusBudget

/-!
用原图见亮试验的实际问数求和。八轮均达到各自最低费用，奇偶任务的九轮达到联合下界。
-/
namespace Xinghan.Marked.Listen.Hear.Census

open Faces Q Tree Mean
variable {n m k i j a b d : Nat} {l L T : List Border}
variable {P R : List (List Border)} {e : Border} {F G : Paint}
variable {t : Border} {x y : State}

def compute (l : List Border) := four .b (Prior.walk l)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
theorem figures : nine.map compute=[143,143,143,143,143,143,143,143,149] := by decide +kernel

theorem prices : nine.map price=[143,143,143,143,143,143,143,143,149] := by
  have q : price=compute := funext units_sum
  rw [q,figures]

theorem first_prices : eight.map price=[143,143,143,143,143,143,143,143] := by
  have s := prices
  rw [nine,List.map_append] at s
  have g := congrArg (List.take 8) s
  have f := List.take_append_of_le_length (l₁:=eight.map price)
    (l₂:=[[rim 11,rim 4,rim 9,rim 0,rim 1]].map price) (by decide : 8≤(eight.map price).length)
  change ((eight.map price)++[[rim 11,rim 4,rim 9,rim 0,rim 1]].map price).take 8=_ at g
  rw [f,List.take_of_length_le (by decide : (eight.map price).length≤8)] at g
  exact g

theorem totals : bill eight=1144 ∧ bill nine=1293 := by
  rw [bill,bill,prices,first_prices]
  exact ⟨rfl,rfl⟩


theorem complete (u : Real P) : proper P := fun _ a => (u _ a).2.1

def Cheapest (d : Nat) (p : List (List Border)) (m : Int) :=
  Best d p ∧ bill p=m ∧ ∀ R,proper R → Reads d R → m≤bill R

theorem top_eight (h : Best d eight) : Cheapest d eight 1144 := by
  refine ⟨h,totals.1,?_⟩
  intro R u f
  have x : 8≤R.length := h.2.2 R f
  have := base_cost u
  omega

theorem joint_prices :
    Cheapest 0 eight 1144 ∧ (∀ d,1<d → d%2=1 → Cheapest d eight 1144) ∧
      ∀ d,0<d → d%2=0 → Cheapest d nine 1293 := by
  refine ⟨top_eight exact_eight,fun _ x y => top_eight (odd_eight x y),?_⟩
  intro d u v
  refine ⟨even_nine u v,totals.2,?_⟩
  intro R a k
  have e : Reads (d/2*2) R := by rwa [show d/2*2=d by omega]
  exact even_bill_floor (reduce_mod (by omega : 0<d/2) e) a

end Xinghan.Marked.Listen.Hear.Census
