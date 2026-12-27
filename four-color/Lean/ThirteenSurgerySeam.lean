import ThirteenSurgeryProject

/-! 切口只在一个团上开口时，外部可以投到团中任一点。 -/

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

def seam (G : Graph V) (A K : V → Prop) :=
  (∀ a b, K a → K b → a ≠ b → G.edge a b) ∧
    (∀ a b, A a → ¬A b → G.edge a b → K a)

noncomputable def pull (A : V → Prop) (x a : V) := if A a then a else x

theorem seam.respects (q : seam G A K) (k : K x) : Surgery.respects G (pull A x) := by
  intro i j e n
  unfold pull at *
  by_cases m : A i
  · by_cases f : A j
    · simpa only [ite_eq_left m,ite_eq_left f] using e
    simp only [ite_eq_left m,ite_eq_right f] at n ⊢
    exact q.1 _ _ (q.2 i j m f e) k n
  by_cases f : A j
  · simp only [ite_eq_right m,ite_eq_left f] at n ⊢
    exact q.1 _ _ k (q.2 j i f m (G.symm e)) n
  simp [m,f] at n

theorem minimum.essential (s : minimum G Y fs) (bd : oriented (border Y))
    (q : seam G A K) (fix : ∀ i, A (Y i)) (k : K x) {t : Face V} (m : t ∈ fs) :
    regular (pull A x) t := by
  apply Classical.byContradiction
  intro n
  have next := project bd s.1 (q.respects k) (fun i => by simp [pull,fix i])
  exact Nat.not_lt_of_le (s.2 _ next) (images_lt m n)

end Xinghan.Joint.Surgery
