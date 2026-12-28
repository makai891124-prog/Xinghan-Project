import FourteenClockSheetHit

/-! 四个窗口的两两投影共六项。交叉体积非零，必能把四个窗口分成两对，各在一个指定面上同时回返。 -/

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

structure Window (V : Type) where
  before : V → Bool
  now : V → Bool
  after : V → Bool

def legal (G : Graph V) (w : Window V) :=
  compatible G w.before w.now ∧ compatible G w.now w.after

def view (G : Graph V) (Y : Seat → V) (w : Window V) (J : V → Int) :=
  legal G w ∧ actual G Y w.before w.now w.after J

def together (G : Graph V) (Y : Seat → V) (w v : Window V) (f : Face V) :=
  hit G Y w.before w.now w.after v.before v.now v.after f

variable {m n h j₀ : Window V}

theorem use_pair (u : view G Y m J₁) (v : view G Y n J₂)
    (e : tri G f.1 f.2.1 f.2.2) (k : double J₁ J₂ f ≠ 0) :
    together G Y m n f := ClockSheet.joined u.1.1 u.1.2 v.1.1 v.1.2 u.2 v.2 e k

def assignment (G : Graph V) (Y : Seat → V) (m n h j₀ : Window V) (f g : Face V) :=
  (together G Y m n f ∧ together G Y h j₀ g) ∨
  (together G Y m h f ∧ together G Y n j₀ g) ∨
  (together G Y m j₀ f ∧ together G Y n h g) ∨
  (together G Y n h f ∧ together G Y m j₀ g) ∨
  (together G Y n j₀ f ∧ together G Y m h g) ∨
  (together G Y h j₀ f ∧ together G Y m n g)

theorem six (J₁ J₂ J₃ J₄ : V → Int) (f : Face V) :
    tile (bundle J₁ J₂ J₃ J₄) f =
      ⟨double J₁ J₂ f,double J₁ J₃ f,double J₁ J₄ f,
        double J₂ J₃ f,double J₂ J₄ f,double J₃ J₄ f⟩ := by
  rw [Exterior.project]
  simp only [Exterior.net,Area.add_faces,List.map_cons,List.sum_cons,List.map_nil,
    List.sum_nil,Int.add_zero,bundle,double]

theorem split (u : view G Y m J₁) (v : view G Y n J₂)
    (w : view G Y h J₃) (d : view G Y j₀ J₄)
    (e : tri G f.1 f.2.1 f.2.2) (e' : tri G g.1 g.2.1 g.2.2)
    (k : volume (tile (bundle J₁ J₂ J₃ J₄) f) (tile (bundle J₁ J₂ J₃ J₄) g) ≠ 0) :
    assignment G Y m n h j₀ f g := by
  simp only [six,volume] at k
  have choose (i j : Window V) (a b : V → Int) (x : view G Y i a) (y : view G Y j b)
      (l : Face V) (o : tri G l.1 l.2.1 l.2.2) :
      double a b l = 0 ∨ together G Y i j l :=
    or_iff_not_imp_left.mpr (use_pair x y o)
  unfold assignment
  grind only [choose]

end Xinghan.Joint.FourWindows
