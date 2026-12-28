import FourteenJointMarkChain

/-! 保留绕行的整张有向边表。跨五圈不记边，沿途的费用在同一张边表上重算。 -/

namespace Xinghan.Joint.TracePrice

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
open Xinghan.Joint.CommonEdge (compatible cutSide)
open Xinghan.Joint.FaceSwitch (inner off fee over possible change)
open Xinghan.Joint.RouteCost (accepts trip atLeast)
variable {p₁ : V → Int}
open Xinghan.Joint.FaceSwitch (avoids)
open Xinghan.Joint.GrowRegion (bypass)
open Xinghan.Joint.FaceSwitch (adjust)
variable {P₁ : V → V → Int}
open Xinghan.Joint.RimLock
variable {weight : Int → Int}
open Xinghan.Joint.SignCount
open Xinghan.Joint.OddFlow (current live)
open Xinghan.Joint.Heights (sameFaces)
variable {R : V → V → Prop} {p₂ : V → Int}

inductive route (R : V → V → Prop) (Y : Seat → V) (x : V) :
    V → List (Edge V) → Prop where
  | start : route R Y x x []
  | step {i j : V} {l : List (Edge V)} (p : route R Y x i l) (e : R i j) :
      route R Y x j ((i,j)::l)
  | rim {i : Seat} {l : List (Edge V)} (p : route R Y x (Y i) l) (j : Seat) :
      route R Y x (Y j) l

theorem list_of (h : trip R W Y x y k) :
    ∃ l, route R Y x y l ∧ total l W = k := by
  induction h with
  | start => exact ⟨[],.start,rfl⟩
  | step _ e ih =>
    obtain ⟨l,t,r⟩ := ih
    exact ⟨_,.step t e,by rw [total_cons,r,Int.add_comm]⟩
  | rim _ j ih =>
    obtain ⟨l,t,r⟩ := ih
    exact ⟨_,.rim t j,r⟩

theorem price (h : route R Y x y D) (W : V → V → Int) : trip R W Y x y (total D W) := by
  induction h with
  | start => exact .start
  | step _ e ih =>
    rw [total_cons,Int.add_comm]
    exact .step ih e
  | rim _ j ih => exact .rim ih j

theorem change_sum (h : route R Y x y D)
    (i : ∀ a b, R a b → U a b - W a b = p b - p a)
    (r : ∀ a b, p (Y a) = p (Y b)) :
    total D (fee U) = total D (fee W) - (p y - p x) := by
  induction h with
  | start => simp [total]
  | step _ e ih =>
    have f := i _ _ e
    rw [total_cons,total_cons,fee,fee]
    omega
  | @rim i _ _ j ih => rw [r j i,ih]

theorem every (h : route R Y x y D) (k : (a,b) ∈ D) : R a b := by
  induction h with
  | start => contradiction
  | step _ e ih =>
    rcases List.mem_cons.mp k with r|r
    · cases r; exact e
    exact ih r
  | rim _ _ ih => exact ih k

theorem each (h : ∀ i j, (i,j) ∈ D → 0 ≤ W i j) (k : (a,b) ∈ D) : W a b ≤ total D W := by
  suffices u : ∀ E : List (Edge V), (∀ i j, (i,j) ∈ E → 0 ≤ W i j) →
      0 ≤ total E W ∧ ((a,b) ∈ E → W a b ≤ total E W) from (u D h).2 k
  intro E
  induction E with
  | nil => simp [total]
  | cons i E ih =>
    obtain ⟨x,y⟩ := i
    intro r
    obtain ⟨s,t⟩ := ih (fun _ _ j => r _ _ (List.mem_cons_of_mem _ j))
    have l := r x y List.mem_cons_self
    rw [total_cons]
    refine ⟨by omega,fun k => ?_⟩
    rcases List.mem_cons.mp k with j|j
    · cases j; omega
    have w := t j
    omega

end Xinghan.Joint.TracePrice
