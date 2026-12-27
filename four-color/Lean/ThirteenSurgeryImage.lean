import ThirteenSurgeryFlow

/-! 把每个面映到三点。若有两点重合，三条有向边对任意反对称权的贡献为零。 -/

namespace Xinghan.Joint.Surgery

open Xinghan.Joint.Stream Pulse Shore
open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K J M N : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

open Xinghan.Ten (Face Edge sides border)
open Xinghan.Shadow (Seat)
open Xinghan.Flux (Surface)
variable {Y : Seat → V} {fs : List (Face V)}

variable {π : V → V}

def regular (π : V → V) (t : Face V) :=
  π t.1 ≠ π t.2.1 ∧ π t.2.1 ≠ π t.2.2 ∧ π t.2.2 ≠ π t.1

noncomputable def imageFace (π : V → V) (t : Face V) :=
  if regular π t then [(π t.1,π t.2.1,π t.2.2)] else []

noncomputable def images (π : V → V) (fs : List (Face V)) := fs.flatMap (imageFace π)

def respects (G : Graph V) (π : V → V) :=
  ∀ a b, G.edge a b → π a ≠ π b → G.edge (π a) (π b)

theorem real_image (m : respects G π) (h : ∀ t ∈ fs, realFace G t) :
    ∀ t ∈ images π fs, realFace G t := by
  intro t p
  obtain ⟨⟨i,j,k⟩,l,r⟩ := List.mem_flatMap.mp p
  obtain ⟨a,b,c⟩ := h _ l
  unfold imageFace at r
  split at r
  · rename_i g
    obtain rfl := List.mem_singleton.mp r
    exact ⟨m _ _ a g.1,m _ _ b g.2.1,m _ _ c g.2.2⟩
  cases r

theorem skew_loop (k : skew W) (x : V) : W x x = 0 := by
  have := k x x
  omega

theorem image_sum (π : V → V) (k : skew W) (t : Face V) :
    total ((imageFace π t).flatMap sides) W =
      total (sides t) (fun i j => W (π i) (π j)) := by
  obtain ⟨a,b,c⟩ := t
  unfold imageFace
  split
  · simp [total,sides]
  rename_i h
  simp only [regular,not_and,Decidable.not_not] at h
  have f := k (π a) (π b)
  have g := k (π b) (π c)
  have r := k (π c) (π a)
  have := skew_loop k (π a)
  have := skew_loop k (π b)
  have := skew_loop k (π c)
  have cases₀ : π a = π b ∨ π b = π c ∨ π c = π a := by grind only
  simp [total,sides]
  rcases cases₀ with e|e|e <;> rw [e] <;> simp [skew_loop k] <;> first | omega | grind only

theorem images_sum (π : V → V) (k : skew W) (fs : List (Face V)) :
    total ((images π fs).flatMap sides) W =
      total (fs.flatMap sides) (fun i j => W (π i) (π j)) := by
  induction fs with
  | nil => rfl
  | cons t fs ih =>
    unfold images at *
    rw [List.flatMap_cons,List.flatMap_append,total_append,image_sum π k,ih,
      List.flatMap_cons,total_append]

end Xinghan.Joint.Surgery
