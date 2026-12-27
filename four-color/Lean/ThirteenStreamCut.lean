import ThirteenStreamPositive

/-! 对任意顶点集合计算流出次数减流入次数。只剩一个出口时可直接读出边的整数净量。 -/

namespace Xinghan.Joint.Stream

open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

noncomputable def diff (K : V → Prop) (a b : V) := unitOf (K a) - unitOf (K b)

noncomputable def out (E : List (V × V)) (K : V → Prop) := total E (diff K)

theorem diff_skew (K : V → Prop) : skew (diff K) := by intro i j; unfold diff; omega

theorem out_positive (pos : 0 < out E K) : ∃ a b, K a ∧ ¬K b ∧ 0 < flow E a b := by
  obtain ⟨a,b,k,q⟩ := pick (diff_skew _) pos
  refine ⟨a,b,?_,?_,k⟩ <;> unfold diff unitOf at q <;> grind only

theorem out_negative (pos : out E K < 0) : ∃ a b, K a ∧ ¬K b ∧ flow E a b < 0 := by
  have eq : out E (fun i => ¬K i) + out E K = 0 := by
    unfold out
    rw [←total_add]
    apply Eq.trans _ (total_zero E)
    apply total_on
    intro i j _
    unfold diff unitOf
    grind only
  obtain ⟨a,b,m,h,q⟩ := out_positive (show 0 < out E (fun i => ¬K i) by omega)
  have r := flow_skew E a b
  exact ⟨b,a,Classical.byContradiction h,m,by omega⟩

theorem out_nonzero (h : out E K ≠ 0) :
    ∃ a b, K a ∧ ¬K b ∧ flow E a b ≠ 0 := by
  by_cases k : 0 < out E K
  · obtain ⟨a,b,m,n,w⟩ := out_positive k
    exact ⟨a,b,m,n,Int.ne_of_gt w⟩
  obtain ⟨a,b,m,n,w⟩ := out_negative (show out E K < 0 by omega)
  exact ⟨a,b,m,n,by omega⟩

theorem out_single (h : K a) (no : ¬K b)
    (unique : ∀ i j, K i → ¬K j → flow E i j ≠ 0 → i = a ∧ j = b) :
    out E K = flow E a b := by
  apply on_net (diff_skew K) (unit_skew a b)
  intro i j m
  have n : flow E j i ≠ 0 := by have r := flow_skew E j i; omega
  have x := unique i j
  have y := unique j i
  unfold diff unitEdge unitOf
  grind only

theorem net_mem (h : flow E a b ≠ 0) : (a,b) ∈ E ∨ (b,a) ∈ E := by
  by_cases t : 0 < flow E a b
  · exact .inl (positive_mem t)
  have n := flow_skew E b a
  exact .inr (positive_mem (by omega))

end Xinghan.Joint.Stream
