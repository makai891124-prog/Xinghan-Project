import ThirteenPulseCut

/-! 三类邻点互斥且穷尽时，三项代数和为零。 -/

namespace Xinghan.Joint.Pulse

open Classical
open Xinghan.Joint.Stream Crossing

variable {V : Type} {E : List (V × V)} {X Y Z : V → Prop} {i j k : V}

variable {U : V → Prop}

def oneOf (a b c : Prop) := (a ∨ b ∨ c) ∧ ¬(a ∧ b) ∧ ¬(a ∧ c) ∧ ¬(b ∧ c)

theorem isolate {a b c d : Prop} (h : a → oneOf b c d) :
    unitOf (a ∧ b) + unitOf (a ∧ c) + unitOf (a ∧ d) = unitOf a := by
  unfold oneOf at h
  unfold unitOf
  grind only

theorem partition_zero (z : out E X = 0)
    (h : ∀ i j, flow E i j ≠ 0 → X i → oneOf (Y j) (Z j) (U j)) :
    flux E X Y + flux E X Z + flux E X U = 0 := by
  unfold flux
  rw [←total_add,←total_add,←z]
  have sk : skew (fun i j => between X Y i j + between X Z i j + between X U i j) := by
    intro a b
    simp only [between]
    omega
  apply on_net sk (diff_skew _)
  intro a b p
  have l := isolate (h a b p)
  have r := isolate (h b a (by rw [flow_skew E]; omega))
  simp only [between,diff]
  omega

theorem unit_or {a b : Prop} (n : ¬(a ∧ b)) :
    unitOf (a ∨ b) = unitOf a + unitOf b := by
  unfold unitOf
  grind only

end Xinghan.Joint.Pulse
