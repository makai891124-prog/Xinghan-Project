import PathsCK
import Sieve

/-!
# CK 四次截面的必经点
每张截面给出一条实际走法和一列嵌套的割。故可讨论所有走法的必经点，
包括任意长、允许折返的走法。随后在同一份 16 点表上作容斥。
-/

namespace Xinghan.Corona

open Xinghan.Kempe (Walk Two)

local instance (z : Frame) : DecidablePred (BC z) := by
  intro i
  unfold BC Two
  infer_instance

def required (z : Frame) (k : V) : Prop :=
  ¬ Walk E (fun i => BC z i ∧ i ≠ k) 1 3

def before (xs : List V) (k : V) : List V := xs.takeWhile fun i => i != k

theorem spine_iff (z : Frame) (xs order : List V)
    (route : strand z.c (z.c 1) (z.c 3) 1 xs = true)
    (last : (3 : V) ∈ xs)
    (cuts : ∀ k ∈ xs, (1 : V) ∈ before order k ∧ (3 : V) ∉ before order k ∧
      ∀ i ∈ before order k, ∀ j, E i j → BC z j ∧ j ≠ k → j ∈ before order k) (k : V) :
    required z k ↔ k ∈ 1 :: xs := by
  refine ⟨must_on_strand xs route last,?_⟩
  intro h
  rcases List.mem_cons.mp h with rfl | hk
  · exact fun path => path.begins.2 rfl
  · obtain ⟨start,stop,closed⟩ := cuts _ hk
    exact sealed_cut symm _ start stop closed

def path0 : List V := [1,5,9,13,15,11,7,3]

theorem must0 (k : V) : required snap0 k ↔ k ∈ path0 := by
  exact spine_iff snap0 [5,9,13,15,11,7,3] [1,5,9,13,15,11,7,3] (by decide) (by decide) (by decide) k

def path5 : List V := [1,6,11,15,14,9,8,3]

theorem must5 (k : V) : required snap5 k ↔ k ∈ path5 := by
  exact spine_iff snap5 [6,11,15,14,9,8,3] [1,6,11,15,14,9,8,3] (by decide) (by decide) (by decide) k

def path10 : List V := [1,5,10,11,7,3]

theorem must10 (k : V) : required snap10 k ↔ k ∈ path10 := by
  exact spine_iff snap10 [5,10,11,7,3] [1,5,9,13,10,11,7,3] (by decide) (by decide) (by decide) k

def path15 : List V := [1,6,11,12,8,3]

theorem must15 (k : V) : required snap15 k ↔ k ∈ path15 := by
  exact spine_iff snap15 [6,11,12,8,3] [1,6,11,12,8,9,14,3] (by decide) (by decide) (by decide) k

def stageAt (t : Fin 4) : Frame :=
  match t.val with
  | 0 => snap0
  | 1 => snap5
  | 2 => snap10
  | _ => snap15

def marks (t : Fin 4) : List V :=
  match t.val with
  | 0 => path0
  | 1 => path5
  | 2 => path10
  | _ => path15

def times : List (Fin 4) := [0,1,2,3]
def vertices : List V := List.finRange 16

theorem read_marks (t : Fin 4) (k : V) : required (stageAt t) k ↔ k ∈ marks t := by
  have h : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · exact must0 _
  · exact must5 _
  · exact must10 _
  · exact must15 _

def allTimes (ts : List (Fin 4)) (k : V) : Bool :=
  ts.all (fun t => decide (k ∈ marks t))

theorem allTimes_spec (ts : List (Fin 4)) (k : V) :
    allTimes ts k = true ↔ Sieve.meet ts (fun t => required (stageAt t)) k := by
  simp only [allTimes,List.all_eq_true,decide_eq_true_eq,← read_marks,Sieve.meet]

def orderTotal (m : Nat) : Nat :=
  (((Sieve.selections times).filter fun s => s.length == m).map
    (fun s => (vertices.filter (allTimes s)).length)).sum

theorem totals : orderTotal 1 = 28 ∧ orderTotal 2 = 24 ∧
    orderTotal 3 = 12 ∧ orderTotal 4 = 3 := by decide

theorem union_marks (k : V) :
    Sieve.hit times (fun t => required (stageAt t)) k ↔ k ≠ 0 ∧ k ≠ 2 ∧ k ≠ 4 := by
  simp only [Sieve.hit,read_marks]
  have check : ∀ j : V, (∃ t ∈ times, j ∈ marks t) ↔ j ≠ 0 ∧ j ≠ 2 ∧ j ≠ 4 := by decide
  exact check k

theorem inclusion_exact :
    Sieve.full vertices times (fun t => required (stageAt t)) =
      (orderTotal 1 : Int) - orderTotal 2 + orderTotal 3 - orderTotal 4 ∧
    Sieve.full vertices times (fun t => required (stageAt t)) = 13 := by
  obtain ⟨h1,h2,h3,h4⟩ := totals
  rw [h1,h2,h3,h4,← Sieve.inclusion_exclusion,
    Sieve.count_congr (fun j _ => union_marks j)]
  have size : Sieve.count vertices (fun j => j ≠ 0 ∧ j ≠ 2 ∧ j ≠ 4) = 13 := by
    have tally : (vertices.filter (fun j => decide (j ≠ 0 ∧ j ≠ 2 ∧ j ≠ 4))).length = 13 := by decide
    unfold Sieve.count Sieve.restrictTo
    refine Eq.trans (congrArg List.length (List.filter_congr ?_)) tally
    intro j _
    exact Bool.eq_iff_iff.mpr (by simp)
  rw [size]
  decide

end Xinghan.Corona
