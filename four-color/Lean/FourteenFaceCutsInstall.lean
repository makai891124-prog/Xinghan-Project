import FourteenFaceCutsOne

/-! 只给真实边选一向。先在圈边填指定值，再在内边填整数解，反向统一取负。 -/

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

theorem nodup (m : sheet G v Y fs) (d : insideList Y fs D) : D.Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp
    (d.nodup_iff.mp (SmallControl.sides_once m.wheel m.shortest))).1).2.1

theorem excludes (m : sheet G v Y fs) (d : insideList Y fs D) (e : (x,y) ∈ border Y) :
    (x,y) ∉ D ∧ (y,x) ∉ D := by
  have u := List.nodup_append.mp (d.nodup_iff.mp (SmallControl.sides_once m.wheel m.shortest))
  exact ⟨fun h => (List.nodup_append.mp u.1).2.2 _ e _ h rfl,fun h =>
    u.2.2 _ (List.mem_append_left _ e) _ (List.mem_map_of_mem (f := Prod.swap) h) rfl⟩

theorem directed (m : sheet G v Y fs) (d : insideList Y fs D) (e : (x,y) ∈ D) :
    (y,x) ∉ D := by
  have u := List.nodup_append.mp (d.nodup_iff.mp (SmallControl.sides_once m.wheel m.shortest))
  exact fun h => u.2.2 _ (List.mem_append_right _ e) _ (List.mem_map_of_mem (f := Prod.swap) h) rfl

noncomputable def install (Y : Seat → V) (D : List (Edge V)) (P U : V → V → Int) (x y : V) :=
  if (x,y) ∈ D then U x y else if (y,x) ∈ D then -U y x
  else if (x,y) ∈ border Y then P x y else if (y,x) ∈ border Y then -P y x else 0

theorem on_rim (m : sheet G v Y fs) (d : insideList Y fs D) (e : (x,y) ∈ border Y) :
    install Y D P U x y = P x y := by
  obtain ⟨i,j⟩ := excludes m d e
  simp [install,i,j,e]

theorem on_list (e : (x,y) ∈ D) : install Y D P U x y = U x y := by
  simp [install,e]

theorem reverses (m : sheet G v Y fs) (d : insideList Y fs D) (P U : V → V → Int)
    (x y : V) : install Y D P U y x = -install Y D P U x y := by
  have f : (x,y) ∈ D → (y,x) ∉ D := directed m d
  have e : (x,y) ∈ border Y → (y,x) ∉ border Y := Surgery.rim_clean m.wheel _ _
  unfold install
  grind only

theorem is_small (r : ∀ x y, (x,y) ∈ border Y → small (P x y)) (h : bounded D U) (x y : V) :
    small (install Y D P U x y) := by
  have i := h x y
  have j := h y x
  have k := r x y
  have l := r y x
  unfold install
  unfold small at *
  grind only

end Xinghan.Joint.FaceCuts
