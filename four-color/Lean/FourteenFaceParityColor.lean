import FourteenBinaryRowsResult

/-! 同值边的另一位必须改变。把每个模二闭合的行系统还原为颜色。 -/

namespace Xinghan.Joint.FaceParity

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
variable {μ h h₁ : V → Bool} {A : V → Prop} {r : List (Face V)} {f : Face V}
open Xinghan.Joint.BinaryRows
open Xinghan.Joint.Relative (one realizes localRule)
open Xinghan.Joint.Repaint (first second)
variable {g : V → Color}

def extendsFirst (G : Graph V) (μ : V → Bool) :=
  ∃ g : V → Color, Proper G.edge g ∧ first g = μ

def stays (g : V → Color) (x y : V) : Int :=
  if first g x = first g y then 1 else if second g x = second g y then 0 else 1

theorem standard (g : V → Color) : basic (first g) (stays g) := by
  refine ⟨?_,fun i j k => by simp [stays,k]⟩
  intro i j
  unfold stays
  grind only

theorem measured (a : Proper G.edge g) (e : G.edge x y) :
    stays g x y = if second g x = second g y then 0 else 1 := by
  have l : first g x = first g y → second g x ≠ second g y :=
    fun i j => a _ _ e (Prod.ext i j)
  unfold stays
  grind only

theorem rows (a : Proper G.edge g) (h : validFaces G fs) : works fs (stays g) := by
  rintro ⟨x,y,z⟩ m
  obtain ⟨i,j,k⟩ := h _ m
  have f : second g x ≠ second g y → second g x ≠ second g z → second g y = second g z :=
    bit_unique
  rw [row_at,measured a i,measured a j,measured a k]
  grind only

theorem lift (d : exact_table G fs) (h : feasible μ fs) : extendsFirst G μ := by
  obtain ⟨W,b,t⟩ := h
  have k : skew G 2 W := by
    intro i j _
    rw [b.1 i j,Int.dvd_iff_emod_eq_zero]
    omega
  obtain ⟨p,e⟩ := d _ _ k (flat_of t)
  refine ⟨fun i => (μ i,parity (p i)),?_,rfl⟩
  intro i j l u
  have q := e _ _ l
  have a : μ i = μ j := congrArg Prod.fst u
  have g : parity (p i) = parity (p j) := congrArg Prod.snd u
  rw [b.2 _ _ a,Int.dvd_iff_emod_eq_zero] at q
  simp only [parity,decide_eq_decide] at g
  omega

theorem exact (m : sheet G v Y fs) :
    extendsFirst (cut G v) μ ↔ check μ fs := by
  rw [← extension (SmallControl.sides_once m.wheel m.shortest)]
  constructor
  · rintro ⟨g,a,rfl⟩
    exact ⟨_,standard g,rows a m.shortest.1.1⟩
  exact lift (StripFlow.integral m)

end Xinghan.Joint.FaceParity
