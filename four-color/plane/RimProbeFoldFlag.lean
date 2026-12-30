import RimProbeGapCount

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {A D J K W : Stamp} {i j t : Time}
variable {s r : Bool} {n : ℕ}

def startsClean (A : Stamp) := ∃ i, ¬ A i ∧ ¬ A (i-1)

def noRunThree (A : Stamp) := ∀ i, A i → A (i+1) → ¬ A (i+2)

def countFront (A : Stamp) (n : ℕ) :=
  ∑ k ∈ Finset.range n, if A (loopTick k) then 1 else (0:ℕ)

def switchFlag (A : Stamp) (i : Time) (s : Bool) :=
  if A i then !s else if A (i-1) then s else true

def flagWalk (A : Stamp) (s : Bool) : ℕ → Bool
  | 0 => s
  | n+1 => switchFlag A (loopTick n) (flagWalk A s n)

lemma loopTick.val (i : Time) : loopTick i.val = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

lemma flagWalk.constant (e : startsClean A) (s r : Bool) :
    flagWalk A s 10 = flagWalk A r 10 := by
  obtain ⟨i,u,v⟩ := e
  have f (n : ℕ) (k : i.val < n) : flagWalk A s n = flagWalk A r n := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [flagWalk,flagWalk]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ k) with l|l
      · simp [←l,loopTick.val,switchFlag,u,v]
      rw [ih l]
  exact f _ i.isLt

lemma flagWalk.count (e : ¬startsClean A) (n : ℕ) :
    flagWalk A true n = true ↔ countFront A n % 2 = 0 := by
  induction n with
  | zero => simp [flagWalk,countFront]
  | succ n ih =>
    have r : countFront A (n+1) =
        countFront A n + if A (loopTick n) then 1 else 0 :=
      Finset.sum_range_succ _ _
    rw [r,flagWalk]
    by_cases d : A (loopTick n)
    · simp only [switchFlag,ite_eq_left d,(by decide : ∀ b : Bool, ((!b) = true) ↔ ¬ b = true)]
      rw [ih]
      omega
    have f : A (loopTick n - 1) := by_contra fun w => e ⟨_,d,w⟩
    simpa only [switchFlag,ite_eq_right d,ite_eq_left f,Nat.add_zero] using ih
end Frontier

end Xinghan.Plane
