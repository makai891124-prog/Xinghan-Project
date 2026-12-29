import FifteenExchangeMinimum
import FifteenExchangeLimit

/-!
两套拆法所需的最少层数分别为一和二。
-/
namespace Xinghan.Marked.Exchange.Sixteen

open Q Pivot Wide

theorem at_left : (decompose panel (readPair movieL)).length = 1 := by
  have n := (at_most_one panel movieL (alt_read _ _ _)).mpr left_two
  obtain ⟨h,_⟩ := shortest (s := panel) (alt_read zero panel left)
  have q := observations.1
  simp only [code,List.cons.injEq] at q
  have w : readPair movieL 2 3 = true := by
    rw [readPair,ite_eq_right (by decide : (2:Nat) ≠ 3)]
    exact q.1
  by_cases a : (decompose panel (readPair movieL)).length = 1
  · exact a
  have y : (decompose panel (readPair movieL)).length = 0 := by omega
  have bad := h 2 (by decide) 3 (by decide)
  change readPair movieL 2 3 = sum (decompose panel (readPair movieL)) 2 3 at bad
  rw [w,List.length_eq_zero_iff.mp y] at bad
  contradiction

theorem at_right : (decompose panel (readPair movieR)).length = 2 := by
  have n : ¬(decompose panel (readPair movieR)).length ≤ 1 :=
    fun k => not_two ((at_most_one _ _ (alt_read _ _ _)).mp k)
  have h : 2*(decompose panel (readPair movieR)).length ≤ 4 :=
    (shortest (s := panel) (alt_read zero panel right)).2.1
  omega

end Xinghan.Marked.Exchange.Sixteen
