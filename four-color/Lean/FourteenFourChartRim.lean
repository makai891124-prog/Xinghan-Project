import FourteenFourDirectionsSeparate

/-! 五个外点各报四个整数。五个连续环位的四个坐标投影，按同一方向同时记录。 -/

namespace Xinghan.Joint.FourChart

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

def bundle (J₁ J₂ J₃ J₄ : V → Int) : V → Point :=
  fun x => ⟨J₁ x,J₂ x,J₃ x,J₄ x⟩

def carries (J : V → Int) (Y : Seat → V) (ω : Seat → Bool) :=
  ∀ i, J (Y i) = one (ω i)

theorem read (e : trace Y p = ω₀) : carries (readOne p) Y ω₀ :=
  fun i => congrArg one (congrFun e i)

noncomputable def onCircle (a b c d : Seat → Bool) :=
  rim (bundle (readOne a) (readOne b) (readOne c) (readOne d)) id

theorem lift (a : carries J₁ Y ω₀) (b : carries J₂ Y ω₁)
    (c : carries J₃ Y ω₂) (d : carries J₄ Y ω₃) :
    rim (bundle J₁ J₂ J₃ J₄) Y = onCircle ω₀ ω₁ ω₂ ω₃ := by
  unfold carries at *
  simp only [onCircle,rim,border,Stream.total,List.map_cons,List.map_nil,Area.wedge,
    bundle,a,b,c,d,readOne,id]

theorem gaps : onCircle (beyond .p) (beyond .q) (beyond .r) (beyond .s) =
    ⟨1,-1,1,1,-1,1⟩ := by rfl

theorem neighbors : onCircle (beside .p) (beside .q) (beside .r) (beside .s) =
    ⟨2,1,-1,2,1,2⟩ := by rfl

theorem frames : onCircle (beside .r) (beside .t) (beside .q) (beside .s) =
    ⟨1,-2,2,1,-2,1⟩ := by rfl

theorem signed_gaps (m : Surface G.edge Y fs) (a : trace Y p = beyond .p)
    (b : trace Y q = beyond .q) (c : trace Y r = beyond .r) (d : trace Y t = beyond .s) :
    pairs (bundle (readOne p) (readOne q) (readOne r) (readOne t)) fs = 1 := by
  rw [Exterior.from_rim m,lift (read a) (read b) (read c) (read d),gaps]
  rfl

theorem signed_side (m : Surface G.edge Y fs) (a : carries J₁ Y (beside .p))
    (b : carries J₂ Y (beside .q)) (c : carries J₃ Y (beside .r)) (d : carries J₄ Y (beside .s)) :
    pairs (bundle J₁ J₂ J₃ J₄) fs = 1 := by
  rw [Exterior.from_rim m,lift a b c d,neighbors]
  rfl

end Xinghan.Joint.FourChart
