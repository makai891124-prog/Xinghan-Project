import FourteenFaceCutsSum

/-! 选中单个面也是允许的区域。因而对所有区域的守恒，逐面精确恢复每个整数指定值。 -/

namespace Xinghan.Joint.FaceCuts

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

def singleton (f : Face V) (x y : V) := (x,y) ∈ sides f

theorem turn (m : sheet G v Y fs) (i : f ∈ fs) (t : CyclicFace fs x y z)
    (e : singleton f x y) : singleton f y z := by
  have a : [f] ⊆ fs := by simpa
  have j := FaceParity.enter m a t (by simpa [singleton] using e)
  simpa [singleton] using CutPath.mem (rotate j)

theorem one_region (m : sheet G v Y fs) (i : f ∈ fs) : region fs (singleton f) := by
  intro x y z t
  exact ⟨turn m i t,fun h => turn m i (rotate (rotate t)) (turn m i (rotate t) h)⟩

theorem outside (d : ∀ i ∈ sides f, ∀ j ∈ ts.flatMap sides, i ≠ j) (Q : Face V → Int) :
    mass ts Q (singleton f) = 0 := by
  induction ts with
  | nil => rfl
  | cons g ts ih =>
    rw [List.flatMap_cons] at d
    obtain ⟨x,y,z⟩ := g
    have e : ¬ singleton f x y :=
      fun p => d _ p _ (List.mem_append_left _ (show (x,y) ∈ sides (x,y,z) from List.mem_cons_self)) rfl
    have h := ih (fun i l j k => d i l j (List.mem_append_right _ k))
    simp [mass_cons,hit,e,h]

theorem perm_mass (t : fs.Perm ts) (Q : Face V → Int) (A : V → V → Prop) :
    mass fs Q A = mass ts Q A := by
  induction t with
  | nil => rfl
  | cons f _ ih => rw [mass_cons,mass_cons,ih]
  | swap => simp only [mass_cons]; omega
  | trans _ _ i j => exact i.trans j

theorem one_mass (m : sheet G v Y fs) (i : f ∈ fs) (Q : Face V → Int) :
    mass fs Q (singleton f) = Q f := by
  have k := List.perm_cons_erase i
  have l := (List.Perm.flatMap_right sides k).nodup_iff.mp (SmallControl.sides_once m.wheel m.shortest)
  rw [List.flatMap_cons] at l
  have e : mass fs Q (singleton f) = mass (f::fs.erase f) Q (singleton f) :=
    perm_mass k _ _
  have b : singleton f f.1 f.2.1 := by rcases f with ⟨x,y,z⟩; exact List.mem_cons_self
  rw [e,mass_cons,outside (List.nodup_append.mp l).2.2]
  simp [hit,b]

theorem recover (m : sheet G v Y fs) (i : f ∈ fs)
    (e : ∀ A, region fs A → request Y fs P (row W) A = request Y fs P Q A) :
    row W f = Q f := by
  have h := e _ (one_region m i)
  unfold request at h
  rw [one_mass m i,one_mass m i] at h
  omega

end Xinghan.Joint.FaceCuts
