import FourteenCornerSumWeave

/-! 先按同一顶点下的相邻面抵消，再合并同一条实边的两个方向。所得是整数零。 -/

namespace Xinghan.Joint.CornerSum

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
open Xinghan.Fixed (switchCube raiseBit cube_off cube_matches)
open Xinghan.SignCube (sum_add sum_swap sum_scale sum_zero)

variable {X Y' : Type} {xs : List X} {f g : X → Int} {p q t : V → Bool}

open SignedSum

open AdjacencySum (simple link)
variable {r : V → Bool} {f₀ g₀ : V → Int}

open KernelMatrix (A)
open AdjacencySum (presents)
open StripFlow (sheet)
open Xinghan.Joint.Forms (constantOn dot probe)
open Xinghan.Joint.BinaryRows (works)
variable {P T : V → V → Int} {L : (V → V → Int) → Int} {J : Seat → V}

open DiskDual (diff)
variable {I R : Type} {z₀ : R} {F : V → V → R} {u₀ : V → I → Bool}
  {B C : V → R → Int} {g h : (I → Bool) → Int}

variable (C₀ : Weave R V fs D) (f₁ g₁ : R → Int)


theorem select (d : simple E) (u : D.Sublist E) (W : V → V → Int) :
    total E (fun x y => A D x y * W x y) = total D W := by
  have h (e : Edge V) (m : e ∈ E) (n : e ∉ D) : A D e.1 e.2 * W e.1 e.2 = 0 := by
    obtain ⟨x,y⟩ := e
    have k : (y,x) ∉ D := fun r => d.2 x y m (u.subset r)
    simp [A,link,mark,n,k]
  rw [FaceParity.restrict_sum (d.1.sublist u) d.1 u.subset h]
  apply total_on
  intro x y e
  simp [A,link,e,mark]

theorem conserved (w : Completion.scene G s v Y fs) (j : presents (cut G v) E)
    (d : simple E) (u : D.Sublist E) (p₀ : V → Int) :
    total D (fun x y => along C₀ f₁ x y * (p₀ x + p₀ y)) = 0 := by
  have h := book w j d (no_price C₀ f₁ p₀)
  simp only [price] at h
  rw [select d u] at h
  exact h.trans (telescopes (List.Subset.refl _) (local_sum C₀ f₁ p₀))

theorem skew : Gauge.skew (cut G v) 2 (along C₀ f₁) := by
  intro x y _
  by_cases h : link D x y
  · obtain ⟨e,k⟩ := C₀.cross _ _ h
    simp only [along,e,k]
    omega
  obtain ⟨e,k⟩ := C₀.stay _ _ h
  simp only [along,e,k]
  omega

theorem flat : Gauge.flat fs 2 (along C₀ f₁) := by
  intro x y z f
  simp only [along,C₀.corner _ _ _ f,C₀.corner _ _ _ (Gauge.rotate f),
    C₀.corner _ _ _ (Gauge.rotate (Gauge.rotate f))]
  omega

end Xinghan.Joint.CornerSum
