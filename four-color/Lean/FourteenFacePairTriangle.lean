import FourteenAlternatingResult

/-! 一个三角面只需看一个二元符号。负号恰好表示三个顶点的二位名字互异。 -/

namespace Xinghan.Joint.FacePair

open Classical
open Xinghan.Reduction
open Xinghan.Boundary (Color Proper Colorable)
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {v x y z a b c d e u w i j : V} {s l : List V}
  {fs ts : List (Face V)} {D E : List (Edge V)} {Y : Seat → V}
  {W U : V → V → Int} {k : Int}

open Relative (one)
open Xinghan.Fixed (switchCube raiseBit cube_off cube_matches)
open Xinghan.SignCube (sum_add sum_swap sum_scale sum_zero)

variable {X Y' : Type} {xs : List X} {f g : X → Int} {p q t : V → Bool}

open SignedSum

open AdjacencySum (simple link)
variable {r : V → Bool} {f₀ g₀ : V → Int}

open IndependentFields (shift translate member)
open KernelThreads (tied)
open Probes (character)
open PairReading (read)
variable {t₀ : V → Bool} {χ : (V → Bool) → Int}

open Alternating (form realizes)
variable {f₁ : Face V} {D' : List (Edge V)}


theorem rotate (x y z : V) (p q : V → Bool) :
    form (sides (x,y,z)) p q = form (sides (y,z,x)) p q := by
  unfold form
  apply congrArg phase
  simp only [sides,total_cons]
  omega

theorem reverse (x y z : V) (p q : V → Bool) :
    form (sides (x,y,z)) p q = form (sides (y,x,z)) p q := by
  unfold form
  apply congrArg phase
  simp only [sides,total_cons,atEnd,opposite]
  omega

theorem read_bit (x y : V) (q : V → Bool) :
    PairReading.read x y q = phase (one (q x) + one (q y)) := by
  have t := SignedSum.distinct (q x) (q y)
  unfold PairReading.read phase
  by_cases k : q x = q y
  · simp [k]; omega
  have r := t.mpr k
  rw [ite_eq_right k]
  split <;> omega

theorem equal_first (t : p x = p y) (z : V) (q : V → Bool) :
    form (sides (x,y,z)) p q = if p x = p z then 1 else PairReading.read x y q := by
  rw [read_bit]
  unfold form
  simp only [sides,total_cons,atEnd,opposite,← t]
  change phase (_ + (_ + (_ + (0 : Int)))) = _
  cases a : p x <;> cases b : p z <;>
    simp [show one true = 1 from rfl,show one false = 0 from rfl,phase]
  all_goals first | omega | (split <;> split <;> omega)

theorem three (x y z : V) (p q : V → Bool) :
    form (sides (x,y,z)) p q = -1 ↔ proper (sides (x,y,z)) p q := by
  have h (i j k : V) (e : p i = p j) :
      form (sides (i,j,k)) p q = -1 ↔
        label p q i ≠ label p q j ∧ label p q j ≠ label p q k ∧ label p q k ≠ label p q i := by
    rw [equal_first e]
    by_cases u : p i = p k
    · simp only [label,PairReading.read,ne_eq,Prod.mk.injEq,← e,← u,ite_true,true_and]
      constructor
      · intro; omega
      rintro ⟨a,b,c⟩
      exact (b (Gauge.bit_unique a (Ne.symm c))).elim
    · simp [label,PairReading.read,← e,u,Ne.symm u]
  have g : proper (sides (x,y,z)) p q ↔
      label p q x ≠ label p q y ∧ label p q y ≠ label p q z ∧ label p q z ≠ label p q x := by
    simp [proper,sides,List.mem_cons,or_imp,forall_and]
  rw [g]
  by_cases e : p x = p y
  · exact h _ _ _ e
  by_cases u : p y = p z
  · rw [rotate,h _ _ _ u]
    grind only
  have k := Gauge.bit_unique u (Ne.symm e)
  rw [rotate,rotate y z x,h _ _ _ k]
  grind only

end Xinghan.Joint.FacePair
