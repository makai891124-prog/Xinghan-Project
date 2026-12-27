import ThirteenObstructionSix

/-! 在有限支撑上，把整数检验还原成禁子式意义下的平面性。由此可在任一非分离无弦圈上补任意一条缺边。 -/

namespace Xinghan.Joint.Obstruction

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

theorem planar_of_atlas (u : Supports G s) (p : atlas G fs) : Planar G := by
  intro H m
  obtain ⟨t,rs,n⟩ := descend u p m
  exact ⟨no_five t n,no_six t n⟩

theorem plane_iff (u : Supports G s) (r : resilient G s) (g : broad G s) :
    Planar G ↔ ∃ fs, atlas G fs :=
  ⟨fun p => get_atlas u p r g,fun ⟨_,v⟩ => planar_of_atlas u v⟩

theorem planar_chord (u : Supports G s) (pl : Planar G) (r : resilient G s)
    (g : broad G s) (h : peripheral G s D) (m : x ∈ nodes D) (n : y ∈ nodes D)
    (d : x ≠ y) (e : ¬G.edge x y) : Planar (addEdge G x y) := by
  obtain ⟨fs,p⟩ := chord_atlas u pl r g h m n d e
  exact planar_of_atlas (add_support u (located u h.closed.choose_spec m)
    (located u h.closed.choose_spec n)) p

end Xinghan.Joint.Obstruction
