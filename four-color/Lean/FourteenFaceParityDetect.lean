import FourteenFaceParityColor

/-! 一个闭合的面集沿跨边必须整簇出现。直接在原定向面表上恢复相邻簇对的反转要求。 -/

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

def selected (μ : V → Bool) (ts : List (Face V)) (x y : V) :=
  μ x ≠ μ y ∧ (x,y) ∈ ts.flatMap sides

theorem enlarge (k : ts ⊆ fs) (t : CyclicFace ts x y z) : CyclicFace fs x y z :=
  t.imp (fun h => k h) (fun h => h.imp (fun r => k r) (fun r => k r))

theorem inclusion (k : ts ⊆ fs) (t : (x,y) ∈ ts.flatMap sides) :
    (x,y) ∈ fs.flatMap sides := by
  obtain ⟨f,m,h⟩ := List.mem_flatMap.mp t
  exact List.mem_flatMap.mpr ⟨f,k m,h⟩

theorem enter (m : sheet G v Y fs) (k : ts ⊆ fs) (t : CyclicFace fs x y z)
    (u : (x,y) ∈ ts.flatMap sides) : CyclicFace ts x y z := by
  obtain ⟨w,f⟩ := side_hit u
  have e := Core.one_third m.wheel m.shortest (rotate (rotate (enlarge k f))) (rotate (rotate t))
  exact e ▸ f

theorem local_rule (m : sheet G v Y fs) (k : ts ⊆ fs) (u : shut μ (ts.flatMap sides)) :
    localRule (cut G v) fs μ (selected μ ts) := by
  constructor
  · intro x y _
    exact ⟨fun ⟨i,t⟩ => ⟨i.symm,u _ _ t i⟩,fun ⟨i,t⟩ => ⟨i.symm,u _ _ t i⟩⟩
  · exact fun _ _ _ a => a.1
  intro x y z t i j
  constructor
  · rintro ⟨_,e⟩
    exact ⟨j,u _ _ (CutPath.mem (rotate (rotate (enter m k t e)))) j.symm⟩
  rintro ⟨_,e⟩
  have a := enter m k (rotate (rotate t)) (u _ _ e j)
  exact ⟨i,CutPath.mem (rotate a)⟩

theorem absent (m : sheet G v Y fs) (i : Seat) :
    (Y (Shadow.next i), Y i) ∉ fs.flatMap sides := by
  have e : (Y i,Y (Shadow.next i)) ∈ border Y := by cases i <;> simp [border,Shadow.next]
  have h : 0 < flow (fs.flatMap sides) (Y i) (Y (Shadow.next i)) := by
    unfold flow
    rw [Surgery.side_sum m.shortest.1 (unit_skew _ _)]
    exact Core.forward_pos e (Surgery.rim_clean m.wheel _ _ e)
  exact Eliminate.no_return (SmallControl.sides_once m.wheel m.shortest) h

def unionOf (G : Graph V) (Y : Seat → V) (μ h : V → Bool) :=
  (∀ x y, G.edge x y → μ x = μ y → h x = h y) ∧ (∀ i, h (Y i) = false)

theorem detect (m : sheet G v Y fs) (k : ts ⊆ fs) (u : shut μ (ts.flatMap sides)) :
    ∃ h, unionOf (cut G v) Y μ h ∧ realizes (cut G v) μ (selected μ ts) h := by
  obtain ⟨h,p,r⟩ := (Relative.equivalence m (Y .p)).mp (local_rule m k u)
  refine ⟨_,⟨r.1,(Repaint.pin m.wheel r p).mp ?_⟩,r⟩
  rintro i ⟨v,t⟩
  exact absent m i (inclusion k (u _ _ t v))

end Xinghan.Joint.FaceParity
