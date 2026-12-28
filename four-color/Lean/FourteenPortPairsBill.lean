import FourteenPortPairsClasses

/-! 两条不同圈边各付一单位。只要所有区域的索取都能满足，就有同一个整数边场同时实现全部读数。 -/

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

noncomputable def coin (Y : Seat → V) (i : Seat) (x _ : V) : Int := if x = Y i then 1 else 0

noncomputable def bill (Y : Seat → V) (i j : Seat) (x y : V) :=
  coin Y i x y + coin Y j x y

theorem count (m : Fixed.Wheel G v Y) (A : V → V → Prop) (i : Seat) :
    total (border Y) (readOn A (coin Y i)) = takes Y A i := by
  cases i <;> simp [total,border,readOn,takes,coin,(CutPath.rim_inj m).eq_iff,Shadow.next]

theorem combined (m : Fixed.Wheel G v Y) (A : V → V → Prop) (i j : Seat) :
    total (border Y) (readOn A (bill Y i j)) = takes Y A i + takes Y A j := by
  have e : readOn A (bill Y i j) =
      fun x y => readOn A (coin Y i) x y + readOn A (coin Y j) x y := by
    funext x y
    unfold readOn bill
    rw [Int.mul_add]
  rw [e,total_add,count m,count m]

theorem exact (m : Fixed.Wheel G v Y) :
    normal fs Q ∧ pays Y fs D Q i₁ i₂ ↔
    (∀ f ∈ fs, double (Q f)) ∧ attainable Y fs D (bill Y i₁ i₂) Q := by
  have n : request Y fs (bill Y i₁ i₂) Q allSides = 0 ↔ mass fs Q allSides = 2 := by
    unfold request
    rw [combined m]
    simp only [takes,all_hit]
    omega
  have t : fits (region fs) D (request Y fs (bill Y i₁ i₂) Q) ↔ pays Y fs D Q i₁ i₂ := by
    apply forall_congr'
    intro A
    apply forall_congr'
    intro _
    unfold request need
    rw [combined m]
    omega
  unfold normal attainable
  rw [t,n,and_assoc]

theorem small_bill (m : Fixed.Wheel G v Y) (t : i₁ ≠ i₂) (x y : V) : small (bill Y i₁ i₂ x y) := by
  have u : Y i₁ ≠ Y i₂ := fun e => t (CutPath.rim_inj m e)
  unfold small bill coin
  grind only

theorem realize (m : sheet G v Y fs) (d : insideList Y fs D)
    (h : normal fs Q) (e : i₁ ≠ i₂) (a : pays Y fs D Q i₁ i₂) :
    ∃ W, narrow (cut G v) fs W ∧ (∀ x y, (x,y) ∈ border Y → W x y = bill Y i₁ i₂ x y) ∧
      ∀ f ∈ fs, row W f = Q f := by
  have j := (exact m.wheel).mp ⟨h,a⟩
  exact FaceCuts.lift m d (fun x y _ => small_bill m.wheel e x y) j.1 j.2

theorem edge_exit (m : sheet G v Y fs) (d : insideList Y fs D) (h : normal fs Q)
    (a : pays Y fs D Q i₁ (Shadow.next i₁)) : Colorable G.edge := by
  have k : i₁ ≠ Shadow.next i₁ := by cases i₁ <;> simp [Shadow.next]
  obtain ⟨W,l,u,_⟩ := realize m d h k a
  apply SquareStep.backward m l (i₁ := Shadow.next i₁)
  intro j
  rw [u _ _ (by cases j <;> simp [border,Shadow.next])]
  have b : Shadow.next j = Shadow.next i₁ ↔ j = i₁ := by
    constructor
    · intro p
      have t := congrArg (fun i => Shadow.next (Shadow.next (Shadow.next (Shadow.next i)))) p
      simpa only [Shadow.cycle] using t
    exact fun l => by rw [l]
  simp only [bill,coin,(CutPath.rim_inj m.wheel).eq_iff,SquareStep.port,b]
  grind only

end Xinghan.Joint.PortPairs
