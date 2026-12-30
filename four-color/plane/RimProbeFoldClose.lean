import RimProbeFoldFlag

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {A D J K W : Stamp} {i j t : Time}
variable {s r : Bool} {n : ℕ}

def readyFlag (A : Stamp) (b : Time → Bool) : Prop :=
  ∀ i, b (i+1) = switchFlag A i (b i)

lemma flagWalk.close (k : flagWalk A s 10 = s) :
    readyFlag A (fun i => flagWalk A s i.val) := by
  intro i
  have e : flagWalk A s (i.val+1) = switchFlag A i (flagWalk A s i.val) := by
    rw [flagWalk,loopTick.val]
  dsimp only
  rw [←e]
  by_cases h : i.val + 1 < 10
  · rw [show (i+1).val=i.val+1 from Nat.mod_eq_of_lt h]
  rw [show (i+1).val = 0 by simp only [Fin.val_add,Fin.val_one]; omega,
    show i.val+1 = 10 by omega,k,flagWalk]

theorem readyFlag.exists_flag (e : startsClean A ∨ countFront A 10 % 2 = 0) :
    ∃ b, readyFlag A b := by
  by_cases h : startsClean A
  · exact ⟨_,flagWalk.close (s:=flagWalk A true 10)
      (flagWalk.constant h (flagWalk A true 10) true)⟩
  exact ⟨_,flagWalk.close ((flagWalk.count h 10).mpr (e.resolve_left h))⟩

structure Thinning (A J : Stamp) : Prop where
  source : ∀ i, J i → A i
  spaced : Sparse J
  prior : ∀ i, A (i+2) → J i ∨ J (i+1) ∨ J (i+2)
end Frontier

end Xinghan.Plane
