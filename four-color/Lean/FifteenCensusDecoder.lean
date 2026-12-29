import FifteenCensusBlend

/-!
整数左逆可以把任意频数逐格恢复。得到二倍单位阵时可在整数上去掉二，得到单位阵时还可以在任意余数下恢复。
-/
namespace Xinghan.Marked.Listen.Hear.Census

open Faces
variable {n m k i j a b d : Nat} {l L T : List Border}
variable {P R : List (List Border)} {e : Border} {F G : Paint}
variable {X Y : Crowd} {p q : Nat → Bool}
variable {c : List Int} {r s : List Border → Int} {w z : Int}

def Delta (w : Int) (i j : Nat) := if j=i then w else 0

def Gives (P : List (List Border)) (w : Int) (i : Nat) (c : List Int) :=
  ∀ j<31,blend c (rows P) (dotRow j)=Delta w i j

def Decodes (P : List (List Border)) (w : Int) :=
  ∀ i<31,∃ c,Gives P w i c

theorem extracts (h : Gives P w i c) (X : Crowd) (u : n≤31) :
    blend c (rows P) (report X n)=if i<n then (X i:Int)*w else 0 := by
  induction n with
  | zero => simp [origin]
  | succ n ih =>
    rw [rec_step,linear,h _ (by omega),ih (by omega),Delta]
    by_cases t : n=i
    · subst n; simp
    rw [ite_eq_right t,Int.mul_zero,Int.add_zero]
    by_cases v : i<n
    · rw [ite_eq_left v,ite_eq_left (by omega : i<n+1)]
    rw [ite_eq_right v,ite_eq_right (by omega : ¬i<n+1)]

theorem consequence (v : Decodes P w) (u : Agree d P X Y) (a : i<31) :
    (X i:Int)*w%(d:Int)=(Y i:Int)*w%(d:Int) := by
  obtain ⟨c,h⟩ := v i a
  have g := combine (part u) c
  rwa [extracts h X (Nat.le_refl _),extracts h Y (Nat.le_refl _),ite_eq_left a,ite_eq_left a] at g

theorem twice (u : Decodes P 2) : Reads 0 P := by
  intro X Y g i a
  have h := consequence u g a
  simp only [Int.natCast_zero,Int.emod_zero] at h
  omega

theorem unit (u : Decodes P 1) (d : Nat) : Reads d P := by
  intro X Y g i a
  have h := consequence u g a
  rwa [Int.mul_one,Int.mul_one,← Int.natCast_emod,← Int.natCast_emod,Int.ofNat_inj] at h

def testRow (P : List (List Border)) (w : Int) (i : Nat) (c : List Int) :=
  (List.range 31).all fun j => decide (blend c (rows P) (dotRow j)=Delta w i j)

def check (P : List (List Border)) (w : Int) (C : List (List Int)) :=
  (List.range 31).all fun i => testRow P w i (C.getD i [])

theorem certify {C : List (List Int)} (h : check P w C=true) : Decodes P w := by
  intro i a
  have g := List.all_eq_true.mp h i (List.mem_range.mpr a)
  refine ⟨C.getD i [],?_⟩
  intro j v
  exact of_decide_eq_true (List.all_eq_true.mp g j (List.mem_range.mpr v))

end Xinghan.Marked.Listen.Hear.Census
