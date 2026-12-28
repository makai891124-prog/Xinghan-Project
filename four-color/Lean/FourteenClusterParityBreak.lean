import FourteenClusterParityPiece

/-! 归纳只检验单个内簇。每次选择一个实际顶点，它所在簇的大小至少为一。 -/

namespace Xinghan.Joint.ClusterParity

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
variable {μ h h₁ : V → Bool} {A : V → Prop} {r : List (Face V)} {f : Face V}
open Xinghan.Joint.BinaryRows
open Xinghan.Joint.Relative (one realizes localRule)
open Xinghan.Joint.Repaint (first second)
variable {g : V → Color}
open Xinghan.Joint.FaceParity
open Xinghan.Joint.Relative (zone shared)
open Xinghan.Euler (neighbors mem_neighbors neighbors_nodup)

def size (s : List V) (h : V → Bool) := weight s (fun _ => 1) h

theorem nonneg (s : List V) (h : V → Bool) : 0 ≤ size s h := by
  induction s with
  | nil => exact Int.le_refl _
  | cons x s ih =>
    unfold size weight at *
    simp only [List.map_cons,List.sum_cons] at *
    split <;> omega

theorem positive (e : x ∈ s) (k : h x = true) : 0 < size s h := by
  induction s with
  | nil => exact (List.not_mem_nil e).elim
  | cons y s ih =>
    have t := nonneg s h
    unfold size weight at *
    simp only [List.map_cons,List.sum_cons] at *
    rcases List.mem_cons.mp e with rfl|p
    · simpa [k] using (show 0 < 1 + (s.map fun i => if h i then (1:Int) else 0).sum from by omega)
    have l := ih p
    split <;> omega

theorem empty (d : V → Int) (u : ¬∃ x ∈ s, h x = true) : weight s d h = 0 := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    have n : h i ≠ true := fun k => u ⟨_,List.mem_cons_self,k⟩
    have e := ih (fun ⟨x,p,t⟩ => u ⟨x,List.mem_cons_of_mem _ p,t⟩)
    unfold weight at *
    simp [n,e]

theorem by_piece (d : V → Int)
    (e : ∀ i ∈ s, enclosed G Y μ i → weight s d (piece G μ i) % 2 = 0)
    (a : unionOf G Y μ h) : weight s d h % 2 = 0 := by
  have all (n : Nat) (b : V → Bool) (w : (size s b).toNat = n) (k : unionOf G Y μ b) :
      weight s d b % 2 = 0 := by
    induction n using Nat.strongRecOn generalizing b with
    | ind n ih =>
      by_cases g : ∃ x ∈ s, b x = true
      · obtain ⟨x,i,f⟩ := g
        have u := interior k f
        have t := rest k (one_piece u)
        have l : 0 < size s (piece G μ x) :=
          positive i (by simp [piece,Relative.refl])
        have q := divide k f s (fun _ => 1)
        have p := nonneg s (takeAway b (piece G μ x))
        have h := ih _ (show (size s (takeAway b (piece G μ x))).toNat < n by
          unfold size at *
          omega) _ rfl t
        have r := e _ i u
        rw [divide k f]
        omega
      rw [empty d g]
      rfl
  exact all _ h rfl a

end Xinghan.Joint.ClusterParity
