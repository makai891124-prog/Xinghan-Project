import FifteenFareRoom

/-!
一对廉价问题分不开的输入，都必须遇到贵题。三个输入得到相同的廉价回答时，第一道贵题之后仍有两人同行，因此至少两人还得再遇到一次。
-/
namespace Xinghan.Marked.Listen.Hear.Fee

open Q DASFoundations Tree

variable {x y a b c : State} {r i j k t u : P}
variable {g : Event} {s : Physical} {p q v : Probe} {l : List Probe} {n : Nat}
variable {m : Nat}

def Twins (x y : State) :=
  ∀ p, fee p<4 → lamp (shape p) x=lamp (shape p) y

theorem reciprocal (f : Twins a b) : Twins b a := fun p h => (f p h).symm

theorem linked (f : Twins a b) (h : Twins a c) : Twins b c :=
  fun p t => (f p t).symm.trans (h p t)

theorem first_charge (e : exact g s) (a : g x=true) (b : g y=true)
    (j : x≠y) (k : Twins x y) : 1≤expensive s x := by
  induction s generalizing g with
  | stop => exact (j (e x y a b rfl)).elim
  | fork p f ih =>
    rw [expensive]
    by_cases u : 4≤fee p
    · simp [bump,u]
    have z := k p (by omega)
    have i := ih (lamp (shape p) x) (less e _) (by simp [branch,a]) (by simp [branch,b,z])
    omega

def costly (s : Physical) (x y : State) := 2≤expensive s x ∧ 2≤expensive s y

theorem second_charge (e : exact g s) (i : g a=true) (j : g b=true) (k : g c=true)
    (x : a≠b) (y : a≠c) (z : b≠c) (u : Twins a b) (v : Twins a c) :
    costly s a b ∨ costly s a c ∨ costly s b c := by
  induction s generalizing g with
  | stop => exact (x (e a b i j rfl)).elim
  | fork p f ih =>
    by_cases d : 4≤fee p
    · have pair (w t : State) (o : g w=true) (l : g t=true)
          (m : w≠t) (n : Twins w t) (h : lamp (shape p) w=lamp (shape p) t) :
          costly (fork p f) w t := by
        have e' := less e (lamp (shape p) w)
        have o' : branch g (shape p) (lamp (shape p) w) w=true := by simp [branch,o]
        have l' : branch g (shape p) (lamp (shape p) w) t=true := by simp [branch,l,h]
        have s1 := first_charge e' o' l' m n
        have s2 := first_charge e' l' o' m.symm (reciprocal n)
        simp only [costly,expensive,bump,d,ite_true,← h]
        omega
      by_cases ab : lamp (shape p) a=lamp (shape p) b
      · exact .inl (pair _ _ i j x u ab)
      by_cases ac : lamp (shape p) a=lamp (shape p) c
      · exact .inr (.inl (pair _ _ i k y v ac))
      have eq {i j k : Bool} (w : i≠j) (q : i≠k) : j=k := by
        revert w q; cases i <;> cases j <;> cases k <;> decide
      exact .inr (.inr (pair _ _ j k z (linked u v) (eq ab ac)))
    have h := u p (by omega)
    have t := v p (by omega)
    have f0 := ih (lamp (shape p) a) (less e _)
      (by simp [branch,i]) (by simp [branch,j,h]) (by simp [branch,k,t])
    simp only [costly,expensive,bump,d,ite_false,Nat.zero_add,← h,← t] at *
    exact f0

end Xinghan.Marked.Listen.Hear.Fee
