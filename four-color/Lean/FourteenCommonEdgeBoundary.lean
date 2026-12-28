import FourteenCommonEdgeSaturated

/-! 把一个区域的内部分界写成有向边表。每条边读一次，朝向由哪侧属于区域唯一决定。 -/

namespace Xinghan.Joint.CommonEdge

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
open Xinghan.Joint.PortPairs
open Xinghan.Joint.SquareStep (label centered)
open Xinghan.Joint.Completion (tones)
open Xinghan.Joint.Directed (path)

def delta (p : V → Int) (x y : V) := p x - p y

noncomputable def boundary (A : V → V → Prop) : List (Edge V) → List (Edge V)
  | [] => []
  | (x,y)::D =>
    if A x y ∧ ¬A y x then (x,y)::boundary A D
    else if A y x ∧ ¬A x y then (y,x)::boundary A D else boundary A D

theorem members : (x,y) ∈ boundary A D ↔ cutSide D A x y := by
  induction D with
  | nil => simp [boundary,cutSide]
  | cons f D ih =>
    obtain ⟨i,j⟩ := f
    rw [boundary]
    unfold cutSide at *
    split
    · rw [List.mem_cons,ih]
      simp only [List.mem_cons,Prod.mk.injEq]
      grind only
    split
    · rw [List.mem_cons,ih]
      simp only [List.mem_cons,Prod.mk.injEq]
      grind only
    rw [ih]
    simp only [List.mem_cons,Prod.mk.injEq]
    grind only

theorem distinct (a : D.Nodup) (b : ∀ x y, (x,y) ∈ D → (y,x) ∉ D) :
    (boundary A D).Nodup := by
  induction D with
  | nil => simp [boundary]
  | cons f D ih =>
    obtain ⟨x,y⟩ := f
    have k := List.nodup_cons.mp a
    have h : (y,x) ∉ D := fun p => b x y List.mem_cons_self (List.mem_cons_of_mem _ p)
    have u := ih k.2 (fun i j l r => b _ _ (List.mem_cons_of_mem _ l) (List.mem_cons_of_mem _ r))
    rw [boundary]
    split
    · exact List.nodup_cons.mpr ⟨fun t => (members.mp t).1.elim k.1 h,u⟩
    split
    · exact List.nodup_cons.mpr ⟨fun t => (members.mp t).1.elim h k.1,u⟩
    exact u

theorem pair_sum (p : V → Int) (A : V → V → Prop) (D : List (Edge V)) :
    total (boundary A D) (delta p) = total D (send A (delta p)) := by
  induction D with
  | nil => rfl
  | cons f D ih =>
    obtain ⟨x,y⟩ := f
    rw [boundary,total_cons]
    have t : send A (delta p) x y =
        if A x y ∧ ¬A y x then delta p x y else if A y x ∧ ¬A x y then delta p y x else 0 := by
      unfold send delta sign hit
      grind only
    rw [t]
    split
    · rw [total_cons,ih]
    split
    · rw [total_cons,ih]
    rw [ih,Int.zero_add]

theorem balance (p : V → Int) (d : insideList Y fs D) (a : region fs A) :
    total (boundary A D) (delta p) = -total (border Y) (readOn A (delta p)) := by
  have k : mass fs (row (delta p)) A = 0 := by
    clear a d
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      obtain ⟨x,y,z⟩ := f
      have e : row (delta p) (x,y,z) = 0 := by rw [row_at]; unfold delta; omega
      simp [mass_cons,e,ih]
  have u := field (W := delta p) a d (fun _ _ _ => rfl) (fun _ _ _ => by unfold delta; omega)
  rw [pair_sum,← u,request,k,Int.zero_sub]

end Xinghan.Joint.CommonEdge
