import FourteenStripFlowArc

/-! 用可达集的补集作测试函数。只要每个测试函数都给出同一端点差，就确实有一条沿指定方向的路。 -/

namespace Xinghan.Joint.StripFlow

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
open Xinghan.Joint.Area (reversed negative)
open Xinghan.Joint.Directed (path)
variable {L M N : V → Prop} {p q : V → Int}

def response (fs : List (Face V)) (L M : V → Prop) (D : List (Edge V)) (a c : V) :=
  ∀ p : V → Int, total D (net fs L M p) = p a - p c

noncomputable def markOut (S : V → Prop) (x : V) : Int := if S x then 0 else 1

theorem rises (h : markOut L x < markOut L y) : L x ∧ ¬ L y := by
  unfold markOut at h
  grind only

theorem along (m : sheet G v Y fs) (b : banks fs L M)
    (u : (fs.flatMap sides).Perm (border Y ++ D ++ D.map Prod.swap))
    (r : response fs L M D a c) : path (arc fs L M) a c := by
  let S := path (arc fs L M) a
  have i : S a := .start
  apply Classical.byContradiction
  intro k
  have t : ¬ S c := k
  have h : total D (net fs L M (markOut S)) < 0 := by
    rw [r]
    simp [markOut,i,t]
  obtain ⟨x,y,j,l⟩ := negative (D := D) (W := net fs L M (markOut S)) h
  have f : (x,y) ∈ fs.flatMap sides :=
    u.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ j))
  have g : (y,x) ∈ fs.flatMap sides :=
    u.mem_iff.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨_,j,rfl⟩))
  obtain ⟨z,e⟩ := side_hit f
  obtain ⟨w,d⟩ := side_hit g
  rcases across m b e d l with ⟨n,s⟩|⟨n,s⟩
  · exact (rises s).2 (.step (rises s).1 n)
  exact (rises s).2 (.step (rises s).1 n)

end Xinghan.Joint.StripFlow
