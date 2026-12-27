import ThirteenSurgeryImage

/-! 固定五圈的映射保持面表证书。若有一张面退化，面表严格缩短。 -/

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

theorem project (bd : oriented (border Y)) (surf : Surface G.edge Y fs)
    (k : respects G π) (fix : ∀ i, π (Y i) = Y i) : Surface G.edge Y (images π fs) := by
  apply by_flow bd (real_image k surf.1)
  intro a b
  have s : skew (fun i j => unitEdge a b (π i) (π j)) := fun _ _ => unit_skew _ _ _ _
  unfold flow
  rw [images_sum π (unit_skew a b),side_sum surf s]
  simp [total,border,fix]

theorem images_le (π : V → V) (fs : List (Face V)) :
    (images π fs).length ≤ fs.length := by
  induction fs with
  | nil => exact Nat.le_refl _
  | cons t fs ih =>
    unfold images at *
    rw [List.flatMap_cons,List.length_append,List.length_cons,imageFace]
    split <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem images_lt {t : Face V} (m : t ∈ fs) (n : ¬regular π t) :
    (images π fs).length < fs.length := by
  induction fs with
  | nil => cases m
  | cons u fs ih =>
    have g := images_le π fs
    unfold images at *
    rw [List.flatMap_cons,List.length_append,List.length_cons,imageFace]
    rcases List.mem_cons.mp m with rfl|p
    · rw [ite_eq_right n,List.length_nil]
      omega
    have r := ih p
    split <;> simp only [List.length_cons,List.length_nil] <;> omega

def minimum (G : Graph V) (Y : Seat → V) (fs : List (Face V)) :=
  Surface G.edge Y fs ∧ ∀ ts, Surface G.edge Y ts → fs.length ≤ ts.length

theorem minimize {fs : List (Face V)} (surf : Surface G.edge Y fs) :
    ∃ ts, minimum G Y ts := by
  by_cases m : ∀ ts, Surface G.edge Y ts → fs.length ≤ ts.length
  · exact ⟨fs,surf,m⟩
  simp only [not_forall,Nat.not_le] at m
  obtain ⟨ts,k,h⟩ := m
  exact minimize k
termination_by fs.length

end Xinghan.Joint.Surgery
