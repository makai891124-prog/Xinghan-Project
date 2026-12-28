import FourteenAxisResult

/-! 逐面追踪一条穿过对边的路。只记定向面侧的整数，沿一条路可以重访同一张面。 -/

namespace Xinghan.Joint.CutPath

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
variable {p q : V → Int}

open Xinghan.Joint.FanField
variable {σ τ ρ : V → V → V → Int} {g : V → Color}
open Xinghan.Shadow (next atSeat)
open Xinghan.Fixed (pos)
open Xinghan.Joint.SignField
variable {o : Seat} {Q R S T : Seat → Int} {m n h : Int}
open Xinghan.Joint.RimSignal
variable {r t : Int}
open Xinghan.Joint.Winding
open Xinghan.Joint.TripleField
open Xinghan.Joint.Clusters (part)
variable {A B C : V → V → V → Prop} {θ : V → V → V → Int}
open Xinghan.Joint.Pieces
variable {e f : Edge V}
open Xinghan.Joint.Axis
variable {i j i₁ i₂ i₃ i₄ : Seat} {α β : Int} {J K : V → V → Int}

noncomputable def dot (x y a b : V) : Int := if a = x ∧ b = y then 1 else 0

noncomputable def pin (e : Edge V) (a b : V) := dot e.1 e.2 a b + dot e.1 e.2 b a

theorem mem (f : CyclicFace fs x y z) : (x,y) ∈ fs.flatMap sides := by
  rcases f with f|f|f <;> exact List.mem_flatMap.mpr ⟨_,f,by simp [sides]⟩

theorem three_ne (m : Completion.scene G s v Y fs) (f : CyclicFace fs x y z) :
    x ≠ y ∧ y ≠ z ∧ z ≠ x := by
  obtain ⟨a,b,c⟩ := tri_edges m.shortest.1.1 f
  exact ⟨fun e => G.irr _ (e ▸ a.1),fun e => G.irr _ (e ▸ b.1),fun e => G.irr _ (e ▸ c.1)⟩

def same (x y z a b c : V) := (a = x ∧ b = y ∧ c = z) ∨
  (b = x ∧ c = y ∧ a = z) ∨ (c = x ∧ a = y ∧ b = z)

theorem dot_total (m : Completion.scene G s v Y fs) (f : CyclicFace fs x y z)
    (t : CyclicFace fs a b c) :
    dot x y a b + dot x y b c + dot x y c a = if same x y z a b c then 1 else 0 := by
  obtain ⟨i,j,k⟩ := three_ne m t
  have e (p q r : V) (w : CyclicFace fs p q r) (h : p = x) (u : q = y) : r = z := by
    subst p q
    exact Core.one_third m.wheel m.shortest (rotate (rotate w)) (rotate (rotate f))
  have r := e _ _ _ t
  have s := e _ _ _ (rotate t)
  have w := e _ _ _ (rotate (rotate t))
  unfold dot same
  grind only

theorem across (m : Completion.scene G s v Y fs) (f : CyclicFace fs x y z)
    (t : CyclicFace fs a b c) :
    (dot x y a b - dot z x a b) + (dot x y b c - dot z x b c) +
      (dot x y c a - dot z x c a) = 0 := by
  have p := dot_total m f t
  have q := dot_total m (rotate (rotate f)) t
  have r : same x y z a b c = same z x y a b c := by
    unfold same
    exact propext (by grind only)
  rw [r] at p
  omega

end Xinghan.Joint.CutPath
