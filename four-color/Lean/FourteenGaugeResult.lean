import FourteenGaugeBit

/-! 第一次对齐标架，第二次分别积分两个通道。还原时保留每张面的有向读数。 -/

namespace Xinghan.Joint.Gauge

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

open Xinghan.Joint.Eliminate
open Xinghan.Joint.Crossing (skip degree_drop)
open Xinghan.Euler (degreeSum)


theorem realize_edges (p : exact_table G fs) (f : validFaces G fs)
    (d : aligned G W) (h : local_frames fs W) :
    ∃ g : V → Color, Proper G.edge g ∧
      ∀ x y, G.edge x y → observed g x y = W x y % 3 := by
  obtain ⟨a,r⟩ := project_bit p f d h 0 (by omega) (by omega)
  obtain ⟨b,t⟩ := project_bit p f d h 1 (by omega) (by omega)
  refine ⟨fun x => (parity (a x),parity (b x)),?_,?_⟩
  · intro x y e q
    have z := (parity_iff (r x y e)).mp (congrArg Prod.fst q)
    have u := (parity_iff (t x y e)).mp (congrArg Prod.snd q)
    omega
  intro x y e
  have z := parity_iff (r x y e)
  have u := parity_iff (t x y e)
  simp only [observed,direction,z,u]
  split
  · omega
  split <;> omega

theorem realize (p : exact_table G fs) (f : validFaces G fs) (h : local_frames fs U) :
    ∃ g : V → Color, Proper G.edge g ∧
      ∀ x y z, CyclicFace fs x y z → turn (observed g) x y z = turn U x y z := by
  obtain ⟨a,e,t⟩ := synchronize p h
  obtain ⟨g,w,r⟩ := realize_edges p f e t
  refine ⟨g,w,?_⟩
  intro x y z m
  obtain ⟨b,_,c⟩ := tri_edges f m
  rw [turn,r _ _ (G.symm c),r _ _ b,← unchanged U a x y z,turn]
  omega

theorem color_iff (p : exact_table G fs) (f : validFaces G fs) :
    Colorable G.edge ↔ ∃ U, local_frames fs U := by
  constructor
  · rintro ⟨g,h⟩
    exact ⟨observed g,colors_local f h⟩
  rintro ⟨U,h⟩
  obtain ⟨g,e,_⟩ := realize p f h
  exact ⟨g,e⟩

end Xinghan.Joint.Gauge
