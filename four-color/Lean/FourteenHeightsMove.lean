import FourteenHeightsLift

/-! 每条有向边给出一个高度差的单边上界。满足所有上界，整数高度就给出同面和的重填。 -/

namespace Xinghan.Joint.Heights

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
open Xinghan.Joint.CommonEdge (compatible fromPanel)
open Xinghan.Joint.SquareStep (read same_read)
variable {q H₁ H₂ : V → Int} {R : V → V → Prop}

theorem patch (a : narrow G fs (centered p)) (b : slope G (centered p) H₁)
    (e : G.edge x y) :
    centered (move p H₁) x y = centered p x y + (H₁ y - H₁ x) ∧
      small (centered (move p H₁) x y) := by
  have i := b _ _ e
  have j := b _ _ (G.symm e)
  rw [a.rev _ _ e] at j
  unfold centered small move at *
  omega

theorem edited (a : narrow G fs (centered p)) (t : validFaces G fs)
    (b : slope G (centered p) H₁) :
    sameFaces fs (centered p) (centered (move p H₁)) := by
  rintro ⟨x,y,z⟩ i
  obtain ⟨e,k,l⟩ := t _ i
  rw [row_at,row_at,(patch a b e).1,(patch a b k).1,(patch a b l).1]
  dsimp only
  omega

theorem of_bound (t : validFaces G fs) (h : ∀ x y, G.edge x y → small (centered p x y)) :
    narrow G fs (centered p) := by
  refine ⟨h,?_,?_⟩
  · intro x y e
    have i := h _ _ e
    unfold small centered at *
    omega
  intro x y z f
  obtain ⟨i,j,k⟩ := tri_edges t f
  exact SquareStep.exact_sum (h _ _ i) (h _ _ j) (h _ _ k)

theorem proper (a : narrow G fs (centered p)) : Proper G.edge (read ∘ p) := by
  intro x y e h
  have k := a.bound _ _ e
  have u := same_read.mp h
  unfold small centered at k
  omega

theorem of_proper (t : validFaces G fs) (h : Proper G.edge (read ∘ p)) :
    narrow G fs (centered p) := by
  apply of_bound t
  intro x y e
  have v : read (p x) ≠ read (p y) := h _ _ e
  simp only [ne_eq,same_read] at v
  unfold small centered
  omega

def fiber (G : Graph V) (Y : Seat → V) (fs : List (Face V)) (p q : V → Int) :=
  Proper G.edge (read ∘ q) ∧ sameRim Y p q ∧ sameFaces fs (centered p) (centered q)

theorem legal (a : narrow G fs (centered p)) (t : validFaces G fs)
    (b : slope G (centered p) H₁) (r : ∀ i, H₁ (Y i) = 0) :
    fiber G Y fs p (move p H₁) := by
  exact ⟨proper (of_bound t (fun _ _ e => (patch a b e).2)),
    fun i => by simp [move,r],edited a t b⟩

theorem extremes (a : slope G W H₁) (b : slope G W H₂) :
    slope G W (fun x => min (H₁ x) (H₂ x)) ∧ slope G W (fun x => max (H₁ x) (H₂ x)) := by
  constructor <;> intro x y e <;> have i := a _ _ e <;> have j := b _ _ e <;> dsimp <;> omega

end Xinghan.Joint.Heights
