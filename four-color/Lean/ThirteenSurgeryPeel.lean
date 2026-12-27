import ThirteenSurgeryMatch

/-! 外圈没有相反有向边时，先逐条取出外圈，再对剩余边配对。 -/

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

def oriented (E : List (Edge V)) := ∀ a b, (a,b) ∈ E → (b,a) ∉ E

theorem one_way {E : List (Edge V)} (r : (b,a) ∉ E) : 0 ≤ flow E a b := by
  apply Int.le_of_not_gt
  intro g
  exact r (positive_mem (show 0 < flow E b a by rw [flow_skew E b a]; omega))

theorem peel (h : noLoops E) (p : oriented D) (q : ∀ a b, flow E a b = flow D a b) :
    ∃ L, E.Perm (D ++ L ++ L.map Prod.swap) := by
  induction D generalizing E with
  | nil => exact matched h q
  | cons e D ih =>
    obtain ⟨a,b⟩ := e
    have r := p a b List.mem_cons_self
    have m : (b,a) ∉ D := fun t => r (List.mem_cons_of_mem _ t)
    have ne : a ≠ b := by rintro rfl; exact r List.mem_cons_self
    have c : unitEdge a b a b = 1 := by simp [unitEdge,unitOf,ne]
    have n : 0 < flow E a b := by
      rw [q,flow,total_cons,c]
      have u := one_way m
      unfold flow at u
      omega
    let F := E.erase (a,b)
    have k : E.Perm ((a,b) :: F) := List.perm_cons_erase (positive_mem n)
    have clean : noLoops F := fun i j g =>
      h i j (k.mem_iff.mpr (List.mem_cons_of_mem _ g))
    have pos : oriented D := fun i j g f => p i j (List.mem_cons_of_mem _ g)
      (List.mem_cons_of_mem _ f)
    have eq (i j : V) : flow F i j = flow D i j := by
      have o := q i j
      unfold flow at *
      rw [perm_total k,total_cons,total_cons] at o
      omega
    obtain ⟨L,z⟩ := ih clean pos eq
    exact ⟨L,k.trans (z.cons _)⟩

end Xinghan.Joint.Surgery
