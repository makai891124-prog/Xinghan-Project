import FourteenFourWindowsPair

/-! 四份来自同一张盘的三时刻窗口。只要它们在五圈上的四个读数给出奇数总量，就能同时找到空间分离和时间配对。 -/

namespace Xinghan.Joint.FourWindows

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
open OuterKernel (trace)
open TwinNumbers (beside beyond)
open StripFlow (sheet)
open SquareTurn (readOne)
variable {α : Type} {F : α → Int} {p q r t t' : V → Bool} {f g : Face V}

open Exterior (Point Six delta minors pf volume rim tile tiles pairs)

variable {J : V → Point} {X Z : Six} {P Q R : Point}

variable {T M' N' : Point}

open FourDirections (independent sameBit)
variable {J₁ J₂ J₃ J₄ : V → Int} {ω₀ ω₁ ω₂ ω₃ : Seat → Bool}

open FourChart (bundle carries found spans)
open SquareTurn (combine compatible clean)
open TetherArea (reads tiedTo whole)
variable {w₀ w₁ w₂ w₃ w₄ w₅ w₆ w₇ : V → Bool}
  {Q R' : V → Prop}
open Chambers (tri)

open ClockSheet (actual hit double)

variable {m n h j₀ : Window V}

def marked (Y : Seat → V) (m : Window V) (ρ : Seat → Bool) :=
  trace Y (combine m.before m.now m.after) = ρ

theorem pick (k : sheet G v Y fs) (a : legal (cut G v) m) (b : marked Y m ω₀) :
    ∃ J, view (cut G v) Y m J ∧ carries J Y ω₀ := by
  obtain ⟨J,d⟩ := ClockSheet.exists_actual k m.before m.now m.after
  have h := FourChart.read b
  exact ⟨J,⟨a,d⟩,fun i => (d.2 i).trans (h i)⟩

def witness (G : Graph V) (Y : Seat → V) (fs : List (Face V)) (m n h j₀ : Window V) :=
  ∃ J₁ J₂ J₃ J₄, view G Y m J₁ ∧ view G Y n J₂ ∧ view G Y h J₃ ∧ view G Y j₀ J₄ ∧
    ∃ f ∈ fs, ∃ g ∈ fs, spans (bundle J₁ J₂ J₃ J₄) f g ∧ assignment G Y m n h j₀ f g

theorem joint (k : sheet G v Y fs) (a : legal (cut G v) m) (b : legal (cut G v) n)
    (c : legal (cut G v) h) (d : legal (cut G v) j₀)
    (i : marked Y m ω₀) (j : marked Y n ω₁) (l : marked Y h ω₂) (u : marked Y j₀ ω₃)
    (r : pf (FourChart.onCircle ω₀ ω₁ ω₂ ω₃) % 2 = 1) :
    witness (cut G v) Y fs m n h j₀ := by
  obtain ⟨J₁,a₁,i₁⟩ := pick k a i
  obtain ⟨J₂,a₂,i₂⟩ := pick k b j
  obtain ⟨J₃,a₃,i₃⟩ := pick k c l
  obtain ⟨J₄,a₄,i₄⟩ := pick k d u
  have t : pairs (bundle J₁ J₂ J₃ J₄) fs % 2 = 1 := by
    rw [Exterior.from_rim k.shortest.1,FourChart.lift i₁ i₂ i₃ i₄,r]
  obtain ⟨f,e,g,e',z⟩ := FourChart.choose t
  refine ⟨_,_,_,_,a₁,a₂,a₃,a₄,f,e,g,e',z,split a₁ a₂ a₃ a₄
    (k.shortest.1.1 f e) (k.shortest.1.1 g e') ?_⟩
  have b' := z.odd
  omega

end Xinghan.Joint.FourWindows
