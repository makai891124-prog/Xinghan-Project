import ThirteenOmitAdjust

/-! 两份非零单位系数必能选择同一个方向相消。合并后的行仍在原图上合法。 -/

namespace Xinghan.Joint.Omit

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Collapse Xinghan.Joint.Excursion
open Xinghan.Joint.FillRim (triangular)
variable {K M R : V → Prop} {m n : V}

open Xinghan.Joint.Meetings
open Xinghan.Joint.Crossing (skew)
open Xinghan.Flux (Integrates)
variable {rows : List (List (Edge V))}
open Xinghan.Joint.Cover
open Xinghan.Joint.FillRim (addEdge add_support)
variable {fs ts us : List (functional V)} {f g q : functional V} {I J : fieldOf V} {o : V}
open Xinghan.Joint.Insert
open Xinghan.Joint.Crossing (skip degree_drop)
open Xinghan.Euler (degreeSum neighbors mem_neighbors)

def merge (f g : functional V) (c : Int) : functional V :=
  fun W => g W + c * f W

def sign (k : Int) := k = 1 ∨ k = -1

theorem merge_valid (m : valid G f) (n : valid G g) {k : Int} (p : sign k) :
    valid G (merge f g k) := by
  constructor
  · intro W T a
    unfold merge
    rw [m.lin,n.lin]
    rcases p with rfl|rfl <;> simp only [Int.one_mul,Int.neg_mul,Int.mul_add,Int.mul_neg] <;> omega
  · intro ψ
    unfold merge
    rw [m.zero,n.zero,Int.mul_zero,Int.add_zero]
  intro W T a b e
  unfold merge
  rw [m.on a b e,n.on a b e]

theorem merge_bound {k : Int} (p : sign k) (f g : functional V) (W : fieldOf V) :
    (merge f g k W).natAbs ≤ (f W).natAbs + (g W).natAbs := by
  unfold merge
  rcases p with rfl|rfl <;> simp only [Int.one_mul,Int.neg_mul] <;> omega

theorem sign_cancel (p : sign (f I)) (q : sign (g I)) :
    ∃ k, sign k ∧ merge f g k I = 0 := by
  by_cases t : f I = g I
  · exact ⟨-1,.inr rfl,by simp [merge,t]; omega⟩
  refine ⟨1,.inl rfl,?_⟩
  unfold merge
  rw [Int.one_mul]
  unfold sign at p q
  omega

theorem switch_off (h : valid G f) (p : sign (f I)) (W : fieldOf V) :
    ∃ n, f (shift W I n) = 0 := by
  rcases p with p|p
  · exact ⟨-f W,by rw [h.lin,p,Int.mul_one]; omega⟩
  exact ⟨f W,by rw [h.lin,p,Int.mul_neg,Int.mul_one]; omega⟩

end Xinghan.Joint.Omit
