import FourteenFourRootsResult

/-! 一个二值观测。指定哪些界面反转。相邻三角面内只检查两条跨边的选择是否相同。 -/

namespace Xinghan.Joint.Relative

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
open Xinghan.Joint.SignField (report)
variable {μ h k₁ : V → Bool} {F R J : V → V → Prop} {g g₁ : V → Color}
  {p : V → Int} {A B : V → Prop} {C : (V → Prop) → (V → Prop) → Prop}

structure localRule (G : Graph V) (fs : List (Face V)) (μ : V → Bool) (F : V → V → Prop) : Prop where
  symm : ∀ x y, G.edge x y → (F x y ↔ F y x)
  only : ∀ x y, G.edge x y → F x y → μ x ≠ μ y
  corner : ∀ x y z, CyclicFace fs x y z → μ x ≠ μ y → μ x ≠ μ z → (F x y ↔ F x z)

def realizes (G : Graph V) (μ : V → Bool) (F : V → V → Prop) (h : V → Bool) :=
  (∀ x y, G.edge x y → μ x = μ y → h x = h y) ∧
  (∀ x y, G.edge x y → (F x y ↔ h x ≠ h y))

noncomputable def one (b : Bool) : Int := if b then 1 else 0

noncomputable def pulse (μ : V → Bool) (F : V → V → Prop) (x y : V) : Int :=
  if F x y then one (μ y) - one (μ x) else 0

theorem backwards (a : localRule G fs μ F) : skew G 0 (pulse μ F) := by
  intro i j e
  simp only [Int.zero_dvd,pulse,a.symm i j e]
  split <;> omega

theorem across_corner (a : localRule G fs μ F) (f : validFaces G fs)
    (t : CyclicFace fs x y z) (k : F x y) :
    pulse μ F x y + pulse μ F y z + pulse μ F z x = 0 := by
  obtain ⟨u,v,w⟩ := tri_edges f t
  have n := a.only _ _ u k
  by_cases b : μ x = μ z
  · have e : F y z := (a.corner y z x (rotate t) (by grind only) n.symm).mpr ((a.symm _ _ u).mp k)
    have d : ¬ F z x := fun h => a.only _ _ w h b.symm
    simp [pulse,k,e,d,b]
    omega
  have j : F z x := (a.symm _ _ w).mpr ((a.corner _ _ _ t n b).mp k)
  have p := bit_unique n b
  have d : ¬ F y z := fun h => a.only _ _ v h p
  simp [pulse,k,j,d,p]
  omega

theorem closed (a : localRule G fs μ F) (f : validFaces G fs) : flat fs 0 (pulse μ F) := by
  intro x y z t
  rw [Int.zero_dvd]
  by_cases i : F x y
  · exact across_corner a f t i
  by_cases j : F y z
  · have l := across_corner a f (rotate t) j
    omega
  by_cases k : F z x
  · have l := across_corner a f (rotate (rotate t)) k
    omega
  simp [pulse,i,j,k]

end Xinghan.Joint.Relative
