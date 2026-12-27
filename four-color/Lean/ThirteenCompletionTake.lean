import ThirteenCompletionDegrees

/-! 优先缩小支撑。若支撑不能缩而还有长圈，就在其上补弦。第二个自然数只在支撑不变时使用。 -/

namespace Xinghan.Joint.Completion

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
open Xinghan.Joint.Rank (triangle_free edge_bounds)
open Xinghan.Joint.Obstruction
open Xinghan.Joint.FillRim (critical_resilient automatic_geometry)
open Xinghan.Boundary (Colorable Proper Color)
open Xinghan.Shadow (Ink Seat)
open Xinghan.Flux (Surface)

theorem complete {G : Graph V} {s : List V} (u : Supports G s) (pl : Planar G)
    (b : ¬Colorable G.edge) :
    ∃ (H : Graph V) (l : List V), l.length ≤ s.length ∧
      Critical H l ∧ Planar H ∧ triangular H l := by
  by_cases k : ∃ (H : Graph V) (l : List V), Minor G H ∧ Supports H l ∧
      l.length < s.length ∧ ¬Colorable H.edge
  · obtain ⟨H,l,m,v,d,e⟩ := k
    obtain ⟨J,t,n,q⟩ := complete v (planarMinor pl m) e
    exact ⟨J,t,by omega,q⟩
  have h : Critical G s := ⟨u,b,fun H l m v d =>
    Classical.byContradiction fun e => k ⟨H,l,m,v,d,e⟩⟩
  by_cases t : triangular G s
  · exact ⟨G,s,Nat.le_refl _,h,pl,t⟩
  have long : ∃ D, peripheral G s D ∧ 3 < D.length := by
    apply Classical.byContradiction
    intro w
    refine t (fun D f => Nat.le_antisymm (Nat.le_of_not_lt (fun p => w ⟨D,f,p⟩)) f.size)
  obtain ⟨D,f,r⟩ := long
  obtain ⟨x,y,a,c,d,e⟩ := diagonal f r
  have g := planar_chord u pl (critical_resilient h) (enough h pl) f a c d e
  have m := located u f.closed.choose_spec a
  have n := located u f.closed.choose_spec c
  have up := plus_two u m n d e
  have low := Euler.degreeSum_lt h.nonempty (density_proved V G s pl u)
  exact complete (add_support u m n) g (add_bad b _ _)
termination_by (s.length,6 * s.length - degreeSum G.edge s)
decreasing_by
  · exact Prod.Lex.left _ _ d
  · apply Prod.Lex.right
    omega

end Xinghan.Joint.Completion
