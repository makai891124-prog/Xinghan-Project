import ThirteenStreamAnchor

/-! 沿有净次数的边去掉所有折返，保留实际经过的相邻边。 -/

namespace Xinghan.Joint.Stream

open Xinghan.Joint.Ordered

open Xinghan.Joint.Crossing

open Classical
open Xinghan.Reduction
open Xinghan.Kempe (Walk Adj)
open Xinghan.Euler (degreeSum neighbors)
open Xinghan.Flux (Integrates)

variable {V : Type} {G H : Graph V} {x y a b c d e z w u v : V} {s l : List V}
  {A B K : V → Prop} {h : V → Bool} {W : V → V → Int}

variable {E D : List (V × V)} {T U : V → V → Int} {F L R : Bool → V → Prop} {i : Bool}

inductive Strand (E : List (V × V)) : V → List V → V → Prop where
  | stop {a : V} : Strand E a [] a
  | step {a b z : V} {l : List V} : active E a b → a ∉ b :: l →
      Strand E b l z → Strand E a (b :: l) z

theorem Strand.tail (r : Strand E a l z) (m : b ∈ a :: l) : ∃ k, Strand E b k z := by
  induction r with
  | stop =>
    simp at m
    subst b
    exact ⟨_,.stop⟩
  | step e n p ih =>
    rcases List.mem_cons.mp m with rfl|t
    · exact ⟨_,.step e n p⟩
    exact ih t

theorem shorten (p : Walk (active E) K a b) : ∃ k, Strand E b k a := by
  induction p with
  | start => exact ⟨_,.stop⟩
  | @step c d _ e _ ih =>
    obtain ⟨k,r⟩ := ih
    by_cases m : d ∈ c :: k
    · exact r.tail m
    exact ⟨_,.step (active_edge e.symm) m r⟩

theorem Strand.follow (r : Strand E a l z) (allow : ∀ i ∈ a :: l, K i) :
    Walk (active E) K a z := by
  induction r with
  | stop => exact .start (allow _ (by simp))
  | step e _ _ ih =>
    have p := ih fun i m => allow i (List.mem_cons_of_mem _ m)
    exact reverse_walk ((reverse_walk p).step (.inr e) (allow _ (by simp)))

theorem Strand.expand (r : Strand E a l z) (first : K a)
    (step : ∀ i j, K i → active E i j → K j) : ∀ i ∈ a :: l, K i := by
  induction r with
  | stop => simpa using first
  | step e _ _ ih =>
    intro i m
    rcases List.mem_cons.mp m with rfl|n
    · exact first
    exact ih (step _ _ first e) i n

theorem Strand.strip (r : Strand E a l z) (t : Traffic G x y F L R E D)
    (first : L i a) : Strip G L i a l z := by
  induction r generalizing i with
  | stop => exact .stop first
  | step e n _ ih =>
    obtain ⟨ab,k⟩ := t.step first e
    exact .step first ab n (ih k)

end Xinghan.Joint.Stream
