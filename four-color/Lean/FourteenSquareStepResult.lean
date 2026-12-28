import FourteenSquareStepRim

/-! 全图可着色当且仅当删点图有一个三值的反对称边场，面和为正负二，五圈上两个相邻单位输入。 -/

namespace Xinghan.Joint.SquareStep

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

theorem only (t : feeds Y i₁ W) : pairOnly Y i₁ W := by
  intro j
  rw [t]
  unfold port
  split <;> simp_all

theorem negative (h : narrow G fs W) : narrow G fs (fun x y => -W x y) := by
  constructor
  · intro x y e
    have u := h.bound _ _ e
    unfold small at *
    omega
  · intro x y e
    rw [h.rev _ _ e]
  intro x y z t
  have u := h.sum _ _ _ t
  unfold double at *
  omega

theorem forward (m : sheet G v Y fs) (a : Colorable G.edge) :
    ∃ i W, narrow (cut G v) fs W ∧ feeds Y i W := by
  obtain ⟨_,⟨i,l⟩,g,b,rfl⟩ := OneSeat.split m.wheel a
  have t := two_ports b m.wheel l
  have u := measure b m.shortest.1.1
  rcases same_sign t (fun j => u.bound _ _ (m.wheel.edge j)) (odd_total m u) with f|f
  · exact ⟨i,_,u,f⟩
  exact ⟨i,_,negative u,f⟩

theorem separate (r : ∀ j, μ (Y j) ≠ μ (Y (Shadow.next j)) ↔ j = i₁ ∨ Shadow.next j = i₁) :
    ∀ j, μ (Y j) = μ (Y i₁) ↔ j = i₁ := by
  have p := r .p
  have q := r .q
  have a := r .r
  have s := r .s
  have t := r .t
  intro j
  cases i₁ <;> simp [Shadow.next] at p q a s t <;> cases j <;> simp <;> grind only

theorem backward (m : sheet G v Y fs) (a : narrow (cut G v) fs W) (r : feeds Y i₁ W) :
    Colorable G.edge := by
  obtain ⟨p,b,u⟩ := decode m a
  have h := only r
  have j : ∀ i, first (read ∘ p) (Y i) ≠ first (read ∘ p) (Y (Shadow.next i)) ↔
      i = i₁ ∨ Shadow.next i = i₁ := by
    intro i
    rw [← h i,u _ _ (m.wheel.edge i)]
    exact not_congr (recovered b (m.wheel.edge i)).symm
  apply Reduction.restore b (k := (first (read ∘ p) (Y i₁),!(read (p (Y i₁))).2))
  intro x e n
  obtain ⟨i,rfl⟩ := OneSeat.seat_of m.wheel e
  have l₁ := congrArg Prod.fst n
  have k := (separate j i).mp l₁
  subst i
  have l := congrArg Prod.snd n
  simp at l

theorem equivalence (m : sheet G v Y fs) :
    Colorable G.edge ↔ ∃ i W, narrow (cut G v) fs W ∧ feeds Y i W :=
  ⟨forward m,fun ⟨_,_,a,r⟩ => backward m a r⟩

end Xinghan.Joint.SquareStep
