import FourteenDetachSwap

/-! 不能删去任何非空一批标记，当且仅当未标记的边仍能把面表连起来。 -/

namespace Xinghan.Joint.Detach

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
open Xinghan.Joint.BinaryRows (works)
variable {L : (V → V → Int) → Int} {T : V → V → Int}
open Xinghan.Joint.Forms (probe vanishes constantOn dot)
open Xinghan.Joint.FaceParity (countAt thin mixed)
open Xinghan.Joint.ChangeField (routes)
open Xinghan.Joint.OddFlow (payment)
open Xinghan.Joint.ParityMarks (reads)
variable {ν : V → Bool}
open Xinghan.Joint.Prescribe (fits realized)
open Xinghan.Joint.FaceParity (diff)
open Xinghan.Joint.SquareStep (pairOnly)
open Xinghan.Joint.Slots (choice includes completion lone compatibleWith)
variable {R : V → V → Int} {θ : Int}
open Xinghan.Joint.TopCut (front checks saturates paid)
open Xinghan.Joint.Prescribe (polarity)
open Xinghan.Joint.Gap (charge balanced)
open Xinghan.Joint.Feasibility (anchor passes)
variable {M N : V → V → Int}

def minimal (Y : Seat → V) (fs : List (Face V)) (D : List (Edge V)) (T : V → V → Int) :=
  ∀ M, routes fs Y D M → contained D M T → contained D T M

theorem clear (p : ∀ x y, (x,y) ∈ D → T x y % 2 = 0 → (A x y ↔ A y x)) :
    contained D (swap T A) T := by
  intro x y i h
  by_cases u : T x y % 2 = 0
  · rw [identical (p _ _ i u),u] at h
    contradiction
  omega

theorem iff_minimal (m : sheet G v Y fs) (d : insideList Y fs D)
    (a : routes fs Y D T) : unbroken fs D T ↔ minimal Y fs D T := by
  constructor
  · intro h M q v₁
    obtain ⟨A,r,l⟩ := difference m d a q
    have t : SingleFrame.crosses D A := by
      apply h A r
      intro x y i k
      apply Classical.byContradiction
      intro c
      have j := l x y i
      rw [switched c,k] at j
      have u := v₁ x y i (by omega)
      omega
    intro x y i p
    rw [l _ _ i,identical (t _ _ i),p]
  intro h A r p x y i
  apply Classical.byContradiction
  intro c
  have q := h _ (valid m d a r) (clear p) _ _ i
  have j : T x y % 2 ≠ 0 := fun k => c (p x y i k)
  have k := q (by omega)
  rw [switched c] at k
  omega

def size (D : List (Edge V)) (T : V → V → Int) := total D (fun x y => T x y % 2)

theorem nonneg (D : List (Edge V)) (T : V → V → Int) : 0 ≤ size D T := by
  induction D with
  | nil => exact Int.le_refl _
  | cons e D ih =>
    obtain ⟨x,y⟩ := e
    unfold size at *
    rw [total_cons]
    omega

theorem sizes (s : contained D M T) :
    size D M ≤ size D T ∧ (size D T ≤ size D M → contained D T M) := by
  induction D with
  | nil => exact ⟨Int.le_refl _,fun _ _ _ i => False.elim (List.not_mem_nil i)⟩
  | cons e D ih =>
    obtain ⟨x,y⟩ := e
    have t := s x y List.mem_cons_self
    obtain ⟨k,h⟩ := ih (fun _ _ i => s _ _ (List.mem_cons_of_mem _ i))
    unfold size at *
    rw [total_cons,total_cons]
    refine ⟨by omega,fun u a b i v₁ => ?_⟩
    rcases List.mem_cons.mp i with r|r
    · cases r
      omega
    exact h (by omega) _ _ r v₁

end Xinghan.Joint.Detach
