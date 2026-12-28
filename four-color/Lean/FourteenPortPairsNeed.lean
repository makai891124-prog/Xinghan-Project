import FourteenPortFieldResult

/-! 给一簇三角面把内部容量扣掉，剩下的量就是这簇至少要向五圈索取的单位数。 -/

namespace Xinghan.Joint.PortPairs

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

open Xinghan.Joint.Gauge
open Xinghan.Joint.Eliminate (validFaces)
open Xinghan.Joint.StripFlow (sheet)
open Xinghan.Joint.OddFlow (insideList)
open Xinghan.Joint.BinaryRows (row row_at)
open Xinghan.Joint.Relative (one)
open Xinghan.Joint.Repaint (first second)
open Xinghan.Joint.OneSeat (single)
variable {g : V → Color} {μ h : V → Bool} {p : V → Int}
  {α β γ δ : Int} {i₁ i₂ : Seat}
open Xinghan.Joint.SquareStep (small double narrow feeds)
variable {A B : V → V → Prop} {F : (V → V → Prop) → Prop}
  {b₁ b₂ : (V → V → Prop) → Int}
open Xinghan.Joint.UnitCuts
variable {Q : Face V → Int} {f : Face V} {P : V → V → Int}
open Xinghan.Joint.FaceCuts
open Xinghan.Joint.PortField (inlet admissible)
variable {i₃ i₄ o : Seat}

def holds (Y : Seat → V) (A : V → V → Prop) (i : Seat) := A (Y i) (Y (Shadow.next i))

noncomputable def takes (Y : Seat → V) (A : V → V → Prop) (i : Seat) :=
  hit A (Y i) (Y (Shadow.next i))

noncomputable def need (fs : List (Face V)) (D : List (Edge V)) (Q : Face V → Int)
    (A : V → V → Prop) := mass fs Q A - capacity D A

def normal (fs : List (Face V)) (Q : Face V → Int) :=
  (∀ f ∈ fs, double (Q f)) ∧ mass fs Q allSides = 2

def pays (Y : Seat → V) (fs : List (Face V)) (D : List (Edge V)) (Q : Face V → Int)
    (i j : Seat) :=
  ∀ A, region fs A → need fs D Q A ≤ takes Y A i + takes Y A j

def modest (fs : List (Face V)) (D : List (Edge V)) (Q : Face V → Int) :=
  ∀ A, region fs A → need fs D Q A ≤ 2

def active (Y : Seat → V) (fs : List (Face V)) (D : List (Edge V)) (Q : Face V → Int)
    (i : Seat) := ∀ A, region fs A → need fs D Q A = 2 → holds Y A i

theorem super (fs : List (Face V)) (D : List (Edge V)) (Q : Face V → Int)
    (A B : V → V → Prop) :
    need fs D Q A + need fs D Q B ≤ need fs D Q (meet A B) + need fs D Q (join A B) := by
  have t := mass_add fs Q A B
  have u := uncross A B D
  unfold need
  omega

theorem read (Y : Seat → V) (A : V → V → Prop) (i : Seat) :
    takes Y A i = if holds Y A i then 1 else 0 := rfl

theorem bound (Y : Seat → V) (A : V → V → Prop) (i : Seat) :
    0 ≤ takes Y A i ∧ takes Y A i ≤ 1 := by
  rw [read]
  split <;> omega

theorem symm (a : pays Y fs D Q i₁ i₂) : pays Y fs D Q i₂ i₁ := by
  intro A f
  rw [Int.add_comm]
  exact a _ f

theorem limited (a : pays Y fs D Q i₁ i₂) : modest fs D Q := by
  intro A f
  have i := bound Y A i₁
  have j := bound Y A i₂
  have b := a _ f
  omega

theorem present (a : pays Y fs D Q i₁ i₂) : active Y fs D Q i₁ := by
  intro A f t
  have j := bound Y A i₂
  have b := a _ f
  rw [read Y A i₁] at b
  split at b
  · assumption
  omega

end Xinghan.Joint.PortPairs
