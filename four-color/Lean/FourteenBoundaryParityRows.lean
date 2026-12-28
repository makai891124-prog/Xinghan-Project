import FourteenBoundaryParityFilter

/-! 面表允许正反两次书写。保留奇次出现时，端点各行、全部核向量和总符号一起留下。 -/

namespace Xinghan.Joint.BoundaryParity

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

open Relative (one)
open Xinghan.Fixed (switchCube raiseBit cube_off cube_matches)
open Xinghan.SignCube (sum_add sum_swap sum_scale sum_zero)

variable {X Y' : Type} {xs : List X} {f g : X → Int} {p q t : V → Bool}

open SignedSum

open AdjacencySum (simple link)
variable {r : V → Bool} {f₀ g₀ : V → Int}

open IndependentFields (shift translate member)
open KernelThreads (tied)
open Probes (character)
open PairReading (read)
variable {t₀ : V → Bool} {χ : (V → Bool) → Int}

open Alternating (form realizes)
variable {f₁ : Face V} {D' : List (Edge V)}

open FacePair (flip)
open AdjacencySum (presents)
open TriangleMass (number)


theorem side_sub (m : ts.Sublist fs) : (ts.flatMap sides).Sublist (fs.flatMap sides) := by
  induction m with
  | slnil => exact .slnil
  | cons a _ ih => rw [List.flatMap_cons]; exact ih.trans (List.sublist_append_right _ _)
  | cons_cons a _ ih => rw [List.flatMap_cons,List.flatMap_cons]; exact ih.append_left _

theorem conserved (d : simple E) (k : D.Nodup) (u : D ⊆ CornerSum.both E)
    (W : V → V → Int) :
    balanced D W ↔ balanced (keep E D) W := by
  have h (v : V) : row D W v % 2 = row (keep E D) W v % 2 := by
    apply parity d k u
    intro x y
    exact Int.add_comm _ _
  simp only [balanced,h]

theorem each (ts : List (Face V)) : closed (ts.flatMap sides) := by
  intro x
  induction ts with
  | nil => rfl
  | cons f ts ih =>
    obtain ⟨a,b,c⟩ := f
    unfold row at ih ⊢
    rw [List.flatMap_cons,total_append]
    have e : ∀ a b c : Int, (a+b+(b+c+(c+a)))%2 = 0 := by intros; omega
    have h : row (sides (a,b,c)) ones x % 2 = 0 := by
      simp only [row,sides,total,ones,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
        Int.add_zero]
      apply e
    unfold row at h
    rw [Int.add_emod,h,ih]; rfl

theorem forced (w : Completion.scene G s v Y fs) (j : presents (cut G v) E)
    (d : simple E) (u : ts.Sublist fs) (n : ts.length % 2 = 1) :
    ∃ x y, hit (ts.flatMap sides) x y ∧ tied (ts.flatMap sides) x y := by
  let D := ts.flatMap sides
  have k : D.Nodup := (SmallControl.sides_once w.wheel w.shortest).sublist (side_sub u)
  have r : D ⊆ CornerSum.both E :=
    fun _ i => CornerSum.extends_edges w j ((side_sub u).subset i)
  have c : closed (keep E D) := (conserved d k r ones).mp (each ts)
  have l := parity d k r (W := fun _ _ => 1) (fun _ _ => rfl)
  rw [repeat_one,repeat_one] at l
  have b : D.length = 3 * ts.length := BinaryRows.triple ts
  have f : (keep E D).length % 2 = 1 := by omega
  obtain ⟨x,y,i,t⟩ := KernelThreads.negative w j d (sub E D) c f
  exact ⟨_,_,(kept.mp i).2,fun p h => t p ((conserved d k r _).mp h)⟩

end Xinghan.Joint.BoundaryParity
