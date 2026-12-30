import RimProbeFoldClose

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {A D J K W : Stamp} {i j t : Time}
variable {s r : Bool} {n : ℕ}

variable {b : Time → Bool}

lemma readyFlag.thin (d : noRunThree A) (f : readyFlag A b) :
    Thinning A (fun i => A i ∧ b i = true) := by
  have bn (i) (k : A i) : b (i+1) = !b i := by simp [f i,switchFlag,k]
  have next (i) : b (i+2) = if A (i+1) then !b (i+1)
      else if A i then b (i+1) else true := by
    rw [←two_ticks,f (i+1)]
    simp [switchFlag]
  refine ⟨fun _ u => u.1,?_,?_⟩
  · intro i m
    have w : b (i+1) = false := by rw [bn i m.1,m.2]; rfl
    refine ⟨fun r => Bool.false_ne_true (w.symm.trans r.2),?_⟩
    intro r
    have g : ¬ A (i+1) := fun e => d _ m.1 e r.1
    have n := r.2
    rw [next,ite_eq_right g,ite_eq_left m.1,w] at n
    contradiction
  intro i u
  by_cases t : b (i+2) = true
  · exact .inr (.inr ⟨u,t⟩)
  rw [next] at t
  by_cases p : A (i+1)
  · rw [ite_eq_left p] at t
    exact .inr (.inl ⟨p,(by decide : ∀ c : Bool, (!c) ≠ true → c = true) _ t⟩)
  rw [ite_eq_right p] at t
  by_cases k : A i
  · rw [ite_eq_left k,bn i k] at t
    exact .inl ⟨k,(by decide : ∀ c : Bool, (!c) ≠ true → c = true) _ t⟩
  simp [k] at t

theorem thinning_exists (d : noRunThree A)
    (e : startsClean A ∨ countFront A 10 % 2 = 0) : ∃ J, Thinning A J := by
  obtain ⟨b,u⟩ := readyFlag.exists_flag e
  exact ⟨_,u.thin d⟩
end Frontier

end Xinghan.Plane
