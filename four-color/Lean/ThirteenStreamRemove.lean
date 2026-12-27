import ThirteenStreamBook

/-! 整对端点同时从表中抽出。其贡献恰为边权乘这个方向的净出现次数。 -/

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

def separate (a b i j : V) := ¬(i = a ∧ j = b) ∧ ¬(i = b ∧ j = a)

noncomputable def except (E : List (V × V)) (a b : V) :=
  E.filter fun e => decide (separate a b e.1 e.2)

theorem drop_pair (sk : skew W) (E : List (V × V)) (a b : V) :
    total E W = total (except E a b) W + flow E a b * W a b := by
  unfold flow except
  induction E with
  | nil => simp [total]
  | cons p d ih =>
    obtain ⟨i,j⟩ := p
    rw [total_cons,total_cons,ih,Int.add_mul]
    by_cases e : i = a ∧ j = b
    · obtain ⟨rfl,rfl⟩ := e
      by_cases t : i = j
      · subst j
        have m := sk i i
        have n : W i i = 0 := by omega
        simp [separate,n]
      simp [separate,unitEdge,unitOf,t,Ne.symm t]
      omega
    by_cases n : i = b ∧ j = a
    · obtain ⟨rfl,rfl⟩ := n
      have t := sk i j
      simp [separate,unitEdge,unitOf,e]
      omega
    have m : ¬ (j = a ∧ i = b) := fun h => n h.symm
    have tt : separate a b i j := ⟨e,n⟩
    rw [List.filter_cons]
    simp [tt,total_cons,unitEdge,unitOf,e,m]
    omega

theorem except_support (e : flow (except E a b) x y ≠ 0) :
    separate a b x y ∧ flow (except E a b) x y = flow E x y := by
  have inside {u v} (m : (u,v) ∈ except E a b) : separate a b u v :=
    of_decide_eq_true (List.mem_filter.mp m).2
  have t : separate a b x y := by
    by_cases h : 0 < flow (except E a b) x y
    · exact inside (positive_mem h)
    have sk := flow_skew (except E a b) x y
    have p := inside (positive_mem (show 0 < flow (except E a b) y x by omega))
    unfold separate at *
    grind only
  have n : unitEdge x y a b = 0 := by
    unfold unitEdge unitOf
    unfold separate at t
    grind only
  refine ⟨t,?_⟩
  have k := drop_pair (unit_skew x y) E a b
  rw [n,Int.mul_zero,Int.add_zero] at k
  exact k.symm

end Xinghan.Joint.Stream
