import ThirteenRankSwap

/-! 有响应的一行至少触及三个不同顶点。图无三角形时分别从同一条边的两端出发，必到达不同的第三点。 -/

namespace Xinghan.Joint.Rank

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Collapse Xinghan.Joint.Excursion
open Xinghan.Joint.FillRim (triangular)
variable {K M R : V → Prop} {m n : V}

open Xinghan.Joint.Meetings
open Xinghan.Joint.Crossing (skew)
open Xinghan.Flux (Integrates)
variable {rows : List (List (Edge V))}
open Xinghan.Joint.Cover
open Xinghan.Joint.FillRim (addEdge add_support)
variable {fs ts us : List (functional V)} {f g q : functional V} {I J : fieldOf V} {o : V}
open Xinghan.Joint.Insert
open Xinghan.Joint.Crossing (skip degree_drop)
open Xinghan.Euler (degreeSum neighbors mem_neighbors)
open Xinghan.Joint.Omit
variable {π : V → V}
open Xinghan.Joint.Transfer

def triangle_free (G : Graph V) :=
  ∀ x y z, G.edge x y → G.edge x z → G.edge y z → False

noncomputable def cost (G : Graph V) (s : List V) (f : functional V) :=
  mass s (point_cost G s f)

theorem cost_min (u : Supports G s) (p : valid G f) (q : active f) :
    6 ≤ cost G s f ∧ (triangle_free G → 8 ≤ cost G s f) := by
  obtain ⟨x,y,v⟩ := q
  have m := trace_edge p v
  obtain ⟨z,r,d⟩ := another u p m
  have xz : x ≠ z := by rintro rfl; exact G.irr _ r.1
  have xy : x ≠ y := by rintro rfl; exact G.irr _ m.1
  have k : [x,y,z].Nodup := by simp [xy,xz,d.symm]
  have a := u.2 _ _ m.1
  have b := (u.2 _ _ r.1).2
  have c : [x,y,z] ⊆ s := by
    intro i t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl|rfl
    · exact a.1
    · exact a.2
    exact b
  have i := at_point u p m
  have j := at_point u p ((traceGraph G f).symm m)
  have l := at_point u p ((traceGraph G f).symm r)
  unfold cost
  constructor
  · have g := mass_part k c (point_cost G s f)
    simp only [mass_cons,show mass [] (point_cost G s f) = 0 from rfl] at g
    omega
  intro t
  obtain ⟨w,h,n⟩ := another u p ((traceGraph G f).symm m)
  have wy : w ≠ y := by rintro rfl; exact G.irr _ h.1
  have wz : w ≠ z := by rintro rfl; exact t _ _ _ m.1 r.1 h.1
  have e : (w :: [x,y,z]).Nodup :=
    List.nodup_cons.mpr ⟨by simp [n,wy,wz],k⟩
  have cc : w :: [x,y,z] ⊆ s := by
    intro a v
    rcases List.mem_cons.mp v with rfl|v
    · exact (u.2 _ _ h.1).2
    exact c v
  have g := mass_part e cc (point_cost G s f)
  have ww := at_point u p ((traceGraph G f).symm h)
  simp only [mass_cons,show mass [] (point_cost G s f) = 0 from rfl] at g
  omega

end Xinghan.Joint.Rank
