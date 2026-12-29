import FifteenCensusSpare

/-!
给定任何可能的前八轮奇偶记录，剩下恰好两种各组奇偶表，差在 11、13、19、21 四格。一次额外的共同读数恰好保留这一位。
-/
namespace Xinghan.Marked.Listen.Hear.Census

open Faces
variable {n m k i j a b d : Nat} {l L T : List Border}
variable {P R : List (List Border)} {e : Border} {F G : Paint}
variable {X Y : Crowd} {p q : Nat → Bool}

def EqualBits (X Y : Crowd) := ∀ i<31,X i%2=Y i%2

theorem added (X : Crowd) :
    left (plus X fourMasks) lastTwo=left X lastTwo+1 := by
  rw [join,show left fourMasks lastTwo=1 from break_even.2.1]

theorem twins (v : Agree 2 eight X Y) :
    EqualBits Y X ∨ EqualBits Y (plus X fourMasks) := by
  by_cases k : left X lastTwo%2=left Y lastTwo%2
  · exact .inl (fun i a => (spare v k i a).symm)
  have p := indistinguishable X
  have a : Agree 2 eight Y (plus X fourMasks) :=
    ⟨v.1.symm.trans p.1,fun l u n => (v.2 l u n).symm.trans (p.2 l u n)⟩
  exact .inr (spare a (by rw [added];omega))

theorem separate (X : Crowd) : ¬EqualBits X (plus X fourMasks) := by
  intro k
  have e := k 10 (by decide)
  rw [plus,show fourMasks 10=1 by rfl] at e
  omega

theorem at_most_one_bit (X : Crowd) :
    Agree 2 eight X (plus X fourMasks) ∧ ¬EqualBits X (plus X fourMasks) ∧
    (∀ Y,Agree 2 eight X Y → EqualBits Y X ∨ EqualBits Y (plus X fourMasks)) ∧
    (∀ Y,Agree 2 eight X Y → left X lastTwo%2=left Y lastTwo%2 → EqualBits X Y) :=
  ⟨indistinguishable X,separate X,fun _ a => twins a,fun _ a k => spare a k⟩

end Xinghan.Marked.Listen.Hear.Census
