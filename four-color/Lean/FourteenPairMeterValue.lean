import FourteenPairMeterScale

/-! 用第二对簇的单位增量测第一对的有向流。读数只来自同一条实边上的交叠。 -/

namespace Xinghan.Joint.PairMeter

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
open Xinghan.Joint.StripFlow
variable {K : V → Prop}

noncomputable def value (fs : List (Face V)) (L M N K : V → Prop) (x y : V) : Int :=
  (if marked fs L M x y then jump N K x y else 0) +
  (if marked fs L M y x then jump N K y x else 0)

theorem symm (fs : List (Face V)) (L M N K : V → Prop) (x y : V) :
    value fs L M N K x y = value fs L M N K y x := by
  unfold value
  omega

theorem evaluate (b : scale G N K p) (e : G.edge x y) :
    value fs L M N K x y = - net fs L M p x y := by
  unfold value net amount
  rw [← b _ _ e,← b _ _ (G.symm e)]
  split <;> split <;> omega

theorem adjacent
    (u : (fs.flatMap sides).Perm (border Y ++ D ++ D.map Prod.swap)) (h : (x,y) ∈ D) :
    (∃ z, CyclicFace fs x y z) ∧ (∃ w, CyclicFace fs y x w) := by
  have a : (x,y) ∈ fs.flatMap sides :=
    u.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ h))
  have b : (y,x) ∈ fs.flatMap sides :=
    u.mem_iff.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩))
  exact ⟨side_hit a,side_hit b⟩

theorem test (m : sheet G v Y fs) (b : scale (cut G v) N K p)
    (u : (fs.flatMap sides).Perm (border Y ++ D ++ D.map Prod.swap)) :
    total D (value fs L M N K) = - total D (net fs L M p) := by
  have h (E : List (Edge V)) (d : E ⊆ D) :
      total E (value fs L M N K) = - total E (net fs L M p) := by
    induction E with
    | nil => rfl
    | cons e E ih =>
      obtain ⟨x,y⟩ := e
      obtain ⟨⟨z,f⟩,_⟩ := adjacent u (show (x,y) ∈ D from d List.mem_cons_self)
      rw [total_cons,total_cons,evaluate b (tri_edges m.shortest.1.1 f).1,
        ih (fun _ h => d (List.mem_cons_of_mem _ h))]
      omega
  exact h _ (fun _ k => k)

end Xinghan.Joint.PairMeter
