import FourteenFaceParitySum

/-! 固定一位的精确判据。逐面非单色加上内部整簇的偶性，等价于存在第二位。 -/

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

theorem count_eq (m : sheet G v Y fs) (t : thin fs μ) (k : ts ⊆ fs)
    (nd : (ts.flatMap sides).Nodup) (u : shut μ (ts.flatMap sides)) :
    ∃ h, unionOf (cut G v) Y μ h ∧
      (ts.length : Int) % 2 = countAt fs h % 2 := by
  obtain ⟨h,e,v⟩ := detect m k u
  have sub : ts.flatMap sides ⊆ fs.flatMap sides := by
    rintro ⟨x,y⟩ r
    exact inclusion k r
  have off : ∀ d ∈ fs.flatMap sides, d ∉ ts.flatMap sides → diff h d.1 d.2 = 0 := by
    rintro ⟨x,y⟩ l b
    obtain ⟨z,f⟩ := side_hit l
    have q := v.2 _ _ (tri_edges m.shortest.1.1 f).1
    have i : h x = h y := Classical.byContradiction fun n => b ((q.mpr n).2)
    simp [diff,i]
  have j := restrict_sum nd (SmallControl.sides_once m.wheel m.shortest) sub off
  have r := mass m e.2
  rw [j,selected_sum m t k v] at r
  exact ⟨_,e,by omega⟩

theorem sufficient (m : sheet G v Y fs) (t : thin fs μ) (a : even (cut G v) Y fs μ) :
    extendsFirst (cut G v) μ := by
  apply (exact m).mpr
  intro ts k nd u
  obtain ⟨h,e,l⟩ := count_eq m t k nd u
  have r := a _ e
  omega

theorem criterion (m : sheet G v Y fs) :
    extendsFirst (cut G v) μ ↔ thin fs μ ∧ even (cut G v) Y fs μ := by
  constructor
  · rintro ⟨g,a,rfl⟩
    exact ⟨not_flat a m.shortest.1.1,actual m a⟩
  exact fun ⟨t,h⟩ => sufficient m t h

end Xinghan.Joint.FaceParity
