import ThirteenPeripheryTest

/-! 对实三角形作整数合成的条件满足闭走加法。三步闭走本身就是一张有向实三角面。 -/

namespace Xinghan.Joint.FillRim

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

open Xinghan.Joint.Periphery Xinghan.Joint.Surgery Xinghan.Joint.Eliminate
open Xinghan.Shadow (Seat)
open Xinghan.Ten (border)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}

def filled (G : Graph V) (D : List (Edge V)) :=
  ∃ fs, validFaces G fs ∧ ∀ i j, flow (fs.flatMap sides) i j = flow D i j

theorem filled_add (G : Graph V) : additive (filled G) := by
  constructor
  · exact ⟨[],fun _ m => (List.not_mem_nil m).elim,fun _ _ => rfl⟩
  rintro A B C ⟨fs,k,l⟩ ⟨ts,m,n⟩ r
  refine ⟨fs ++ ts,?_,fun i j => ?_⟩
  · intro t g
    exact (List.mem_append.mp g).elim (k t) (m t)
  rw [List.flatMap_append,net_add,l,n,r]

theorem descend (h : Travel G.edge a a D) (n : v ∉ nodes D) {i j : V} (k : (i,j) ∈ D) :
    (cut G v).edge i j :=
  ⟨travel_uses h i j k,fun e => n (e ▸ at_source k),fun e => n (e ▸ arrived h k)⟩

theorem three_walk (h : Travel G.edge a a D) (l : D.length = 3) :
    ∃ b c, D = sides (a,b,c) := by
  cases h with
  | here => simp at l
  | next _ m =>
    cases m with
    | here => simp at l
    | next _ p =>
      cases p with
      | here => simp at l
      | next _ z =>
        cases z with
        | here => exact ⟨_,_,rfl⟩
        | next => simp at l

theorem filled_triangle (h : Travel G.edge a a D)
    (n : v ∉ nodes D) (l : D.length = 3) : filled (cut G v) D := by
  obtain ⟨b,c,rfl⟩ := three_walk h l
  refine ⟨[(a,b,c)],?_,fun _ _ => rfl⟩
  intro t m
  obtain rfl := List.mem_singleton.mp m
  exact ⟨descend h n (by simp [sides]),descend h n (by simp [sides]),descend h n (by simp [sides])⟩

end Xinghan.Joint.FillRim
