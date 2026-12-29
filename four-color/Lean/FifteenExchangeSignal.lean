import FifteenExchangeCost

/-!
同一组真边上的放点能同时拿到非零读数。只看前五个二值读数，任何固定预测函数都会错一次。
-/
namespace Xinghan.Marked.Exchange.Sixteen

open Q Pivot Wide

def chosen : Nat → Nat := mark panel 2 3

theorem certify {ls : List (List Nat)} {label : Nat → List Nat}
    (f : fits web label ls = true) (r : checkRows (zero++panel) ls = true)
    (m : ls.length = 8) (a : light zero panel ls 2 3 = true) :
    LiveFilm (zero++panel) ls chosen ∧ ∃ c, Proper web c := by
  have n : (zero++panel).Nodup := by decide
  have u := (checkRows_iff.mp r).2
  have d : degreeZero (zero++panel) ls chosen := by rw [degreeZero,m]; decide
  obtain ⟨h,b⟩ := film_certificate n u d f (of_decide_eq_true a)
  exact ⟨⟨n,u,d,h⟩,b⟩

theorem shared :
    LiveFilm (zero++panel) left chosen ∧ LiveFilm (zero++panel) right chosen ∧
    ∃ c, Proper web c := by
  have h := observations
  simp only [code,List.cons.injEq,and_true] at h
  have a := certify frame.1 (by decide) rfl h.1.1
  have b := certify frame.2.1 (by decide) rfl h.2.1
  exact ⟨a.1,b.1,a.2⟩

def firstFive (w : Nat → Nat → Bool) := (code w).take 5

theorem indistinguishable : ¬ ∃ f : List Bool → Bool,
    f (firstFive movieL) = movieL 0 1 ∧ f (firstFive movieR) = movieR 0 1 := by
  rintro ⟨f,h,k⟩
  have e : firstFive movieL = firstFive movieR := by
    rw [firstFive,firstFive,observations.1,observations.2]; rfl
  have a := observations
  simp only [code,List.cons.injEq,and_true] at a
  have d := h.symm.trans ((congrArg f e).trans k)
  rw [a.1.2.2.2.2.2,a.2.2.2.2.2.2] at d
  contradiction

end Xinghan.Marked.Exchange.Sixteen
