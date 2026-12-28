import FourteenFaceCutsInstall

/-! 可实现的整数面和恰由总量与每个区域的净额上界决定。无须预设原图的一份着色。 -/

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

theorem recover_all (m : sheet G v Y fs) (d : insideList Y fs D)
    (h : fulfills (region fs) D (request Y fs P Q) U) (i : f ∈ fs) :
    row (install Y D P U) f = Q f := by
  apply recover (P := P) m i
  intro A a
  rw [field a d (fun _ _ e => on_rim m d e) (fun x y _ => reverses m d P U x y),h.2 _ a]
  unfold total
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨x,y⟩ t
  simp only [send,on_list t]

theorem lift (m : sheet G v Y fs) (d : insideList Y fs D)
    (p : ∀ x y, (x,y) ∈ border Y → small (P x y)) (k : ∀ f ∈ fs, double (Q f))
    (a : attainable Y fs D P Q) :
    ∃ W, narrow (cut G v) fs W ∧ (∀ x y, (x,y) ∈ border Y → W x y = P x y) ∧
      ∀ f ∈ fs, row W f = Q f := by
  obtain ⟨U,h⟩ := enough (family fs) (additivity a.1) a.2 (nodup m d)
  let W := install Y D P U
  have u : ∀ f ∈ fs, row W f = Q f := fun _ e => recover_all m d h e
  have e : ∀ f ∈ fs, double (row W f) := fun f t => (u f t).symm ▸ k f t
  refine ⟨W,⟨fun _ _ _ => is_small p h.1 _ _,fun _ _ _ => reverses m d P U _ _,?_⟩,
    fun _ _ r => on_rim m d r,u⟩
  intro x y z t
  rcases t with t|t|t <;> have j := e _ t <;> rw [row_at] at j <;> unfold double at * <;> omega

theorem on_all (D : List (Edge V)) (W : V → V → Int) :
    total D (send allSides W) = 0 := by
  induction D with
  | nil => rfl
  | cons e D ih =>
    obtain ⟨x,y⟩ := e
    rw [total_cons,ih]
    simp [send,sign,all_hit]

theorem lower (m : sheet G v Y fs) (d : insideList Y fs D) (a : narrow (cut G v) fs W)
    (p : ∀ x y, (x,y) ∈ border Y → W x y = P x y) :
    (∀ f ∈ fs, double (row W f)) ∧ attainable Y fs D P (row W) := by
  have t (A : V → V → Prop) (b : region fs A) :=
    field b d p (fun _ _ e => a.rev _ _ (OddFlow.edgeOf m d e))
  refine ⟨?_,(t _ (all_region fs)).trans (on_all D W),?_⟩
  · rintro ⟨x,y,z⟩ e
    rw [row_at]
    exact a.sum _ _ _ (.inl e)
  intro A b
  rw [t _ b]
  exact limit (fun _ _ e => a.bound _ _ (OddFlow.edgeOf m d e)) A

end Xinghan.Joint.FaceCuts
