import ThirteenCoverBudget

/-! 把闭走化成对整数边读数的线性检验，保留每一行依赖的实边和公共顶点势。 -/

namespace Xinghan.Joint.Cover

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

abbrev fieldOf (V : Type) := V → V → Int
abbrev functional (V : Type) := fieldOf V → Int

def delta (ψ : V → Int) : fieldOf V := fun i j => ψ j - ψ i

def shift (W T : fieldOf V) (n : Int) : fieldOf V := fun i j => W i j + n * T i j

theorem delta_skew (ψ : V → Int) : skew (delta ψ) := by
  intro i j
  unfold delta
  omega

theorem shift_skew {T : fieldOf V} (w : skew W) (t : skew T) (n : Int) :
    skew (shift W T n) := by
  intro i j
  unfold shift
  rw [w i j,t i j,Int.mul_neg]
  omega

structure valid (G : Graph V) (r : functional V) : Prop where
  lin : ∀ W T n, r (shift W T n) = r W + n * r T
  zero : ∀ ψ, r (delta ψ) = 0
  on : ∀ {W T}, skew W → skew T → (∀ i j, G.edge i j → W i j = T i j) → r W = r T

noncomputable def signal (z : Int) : Nat := if z = 0 then 0 else 1

structure atlas (G : Graph V) (fs : List (functional V)) : Prop where
  ok : ∀ r ∈ fs, valid G r
  load : ∀ i j, mass fs (fun r => (r (unitEdge i j)).natAbs) ≤ 2
  find : ∀ W, skew W → ¬ Integrates G.edge W →
    2 ≤ mass fs (fun r => signal (r W))

theorem valid.clear {r : functional V} (m : valid G r) (k : skew W)
    (q : Integrates G.edge W) : r W = 0 := by
  obtain ⟨ψ,e⟩ := q
  exact (m.on k (delta_skew ψ) e).trans (m.zero _)

theorem travel_valid (h : Travel G.edge x x D) : valid G (total D) := by
  constructor
  · intro W T n
    clear h
    induction D with
    | nil => simp [total]
    | cons t D ih =>
      obtain ⟨a,b⟩ := t
      rw [total_cons,total_cons,total_cons,ih,Int.mul_add]
      unfold shift
      omega
  · intro ψ
    exact (h.telescopes (W := delta ψ) (ψ := ψ) (fun _ _ _ => rfl)).trans (Int.sub_self _)
  · intro W T _ _ e
    exact total_on (fun i j t => e i j (Eliminate.travel_uses h _ _ t))

end Xinghan.Joint.Cover
