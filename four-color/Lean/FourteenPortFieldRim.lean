import FourteenFaceCutsResult

/-! 边界所占的两个单位只由一个真实的五席位置决定。区域若含其中的一个角，就要扣掉对应的一个单位。 -/

namespace Xinghan.Joint.PortField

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
open Xinghan.Joint.SquareStep (port)

noncomputable def inlet (Y : Seat → V) (i : Seat) (x y : V) : Int :=
  if x = Y i ∨ y = Y i then 1 else 0

theorem paid (m : Fixed.Wheel G v Y) (i j : Seat) :
    inlet Y i (Y j) (Y (Shadow.next j)) = port i j := by
  simp [inlet,port,(CutPath.rim_inj m).eq_iff]

theorem unit (Y : Seat → V) (i : Seat) (x y : V) : small (inlet Y i x y) := by
  unfold small inlet
  split <;> omega

theorem two (m : Fixed.Wheel G v Y) (i : Seat) :
    total (border Y) (readOn allSides (inlet Y i)) = 2 := by
  have h (k : Seat) := paid m i k
  have p := h .p
  have q := h .q
  have r := h .r
  have s := h .s
  have t := h .t
  simp only [Shadow.next] at p q r s t
  simp [total,border,readOn,all_hit,p,q,r,s,t]
  cases i <;> simp [port,Shadow.next]

theorem cover (m : Fixed.Wheel G v Y) (t : feeds Y i₁ W) :
    ∀ x y, (x,y) ∈ border Y → W x y = inlet Y i₁ x y := by
  have h (k : Seat) := (t k).trans (paid m i₁ k).symm
  intro x y e
  simp only [border,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at e
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h .p
  · exact h .q
  · exact h .r
  · exact h .s
  exact h .t

theorem trigger (m : Fixed.Wheel G v Y)
    (p : ∀ x y, (x,y) ∈ border Y → W x y = inlet Y i₁ x y) : feeds Y i₁ W := by
  intro j
  exact (p _ _ (by cases j <;> simp [border,Shadow.next])).trans (paid m i₁ j)

end Xinghan.Joint.PortField
