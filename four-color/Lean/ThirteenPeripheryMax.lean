import ThirteenPeripheryRegion

/-! 避开区域再扩大一步就不再有反例时，其所有外邻点都必须出现在同一条最短反例闭走上。 -/

namespace Xinghan.Joint.Periphery

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Ten (Edge Face sides)
open Xinghan.Joint.Stream

variable {V : Type} {G H : Graph V} {x y z a b c d e u v w i j : V} {s l : List V}
variable {A B C D E F L N : List (Edge V)} {S T U : V → Prop} {P : List (Edge V) → Prop}
variable {W : V → V → Int}

structure lastRegion (G : Graph V) (s : List V) (x : V) (P : List (Edge V) → Prop)
    (S : V → Prop) : Prop extends region G s x S where
  fails : ¬ works G P S
  next : ∀ i, beside G S i → works G P (extra S i)

theorem maximize (u : Supports G s) {S : V → Prop}
    (r : region G s x S) (n : ¬works G P S) : ∃ T, lastRegion G s x P T := by
  by_cases g : ∀ i, beside G S i → works G P (extra S i)
  · exact ⟨_,r,n,g⟩
  simp only [not_forall] at g
  obtain ⟨i,k,h⟩ := g
  have a := r.grow k u
  have y := less_room (a.inside i (.inr rfl)) k.1
  exact maximize u a h
termination_by room s S

theorem lastRegion.first (t : lastRegion G s x P S) : ∃ a D, shortest G P S a D := by
  have n := t.fails
  unfold works at n
  simp only [not_forall] at n
  obtain ⟨a,D,h,k,l⟩ := n
  exact choose_short h k l

theorem lastRegion.must (t : lastRegion G s x P S) (h : shortest G P S a D)
    (k : beside G S i) : i ∈ nodes D := by
  apply Classical.byContradiction
  intro n
  apply h.bad (t.next i k _ _ h.route ?_)
  intro l p
  rintro (w|rfl)
  · exact h.off l p w
  exact n p

end Xinghan.Joint.Periphery
