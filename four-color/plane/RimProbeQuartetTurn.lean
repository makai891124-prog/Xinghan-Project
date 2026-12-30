import RimProbeQuartetFourth

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {P Q L M : ℕ → Hue} {t i : ℕ} {a b c d e f g h r s : Hue}

def windPair (P Q : ℕ → Hue) (i : ℕ) :=
  if i%20 < 10 then P (i%20) else Q (i%20 - 10)

lemma windPair.returning (P Q : ℕ → Hue) (i : ℕ) :
    windPair P Q (i+20) = windPair P Q i := by simp [windPair]

lemma windPair.first (k : P 10 = Q 0) (u : i ≤ 10) : windPair P Q i = P i := by
  rcases eq_or_lt_of_le u with rfl|d
  · exact k.symm
  simp only [windPair,Nat.mod_eq_of_lt (show i < 20 by omega),ite_eq_left d]

lemma windPair.last (k : Q 10 = P 0) (u : i ≤ 10) : windPair P Q (i+10) = Q i := by
  rcases eq_or_lt_of_le u with rfl|d
  · exact k.symm
  rw [windPair,Nat.mod_eq_of_lt (show i+10 < 20 by omega),ite_eq_right (by omega),
    Nat.add_sub_cancel]

structure Quartet (P Q L M : ℕ → Hue) : Prop where
  frame : ∀ i, i ≤ 10 → FourNames (P i) (L i) (M i) (Q i)
  main : ∀ i, i < 10 → tonePair (P i) (P (i+1))
  lower : ∀ i, i < 10 → tonePair (L i) (L (i+1))
  upper : ∀ i, i < 10 → tonePair (M i) (M (i+1))
  first : P 10 = Q 0
  last : Q 10 = P 0
  same : L 10 = L 0
  barred : ∀ i, i < 10 → verticalStep (P i) (Q i)

lemma Quartet.flip (k : Quartet P Q L M) (l : i < 10) : tonePair (Q i) (Q (i+1)) :=
  fourth_move (k.frame i (by omega)) (k.frame (i+1) l)
    (k.main i l) (k.lower i l) (k.upper i l)

lemma Quartet.loop (k : Quartet P Q L M) (i : ℕ) :
    tonePair (windPair P Q i) (windPair P Q (i+1)) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases y : 20 ≤ i
    · have t := ih (i-20) (by omega)
      rw [show i=i-20+20 by omega,show i-20+20+1=i-20+1+20 by omega,
        windPair.returning,windPair.returning]
      exact t
    by_cases e : i < 10
    · rw [windPair.first k.first (by omega : i ≤ 10),windPair.first k.first e]
      exact k.main _ e
    have q := k.flip (show i-10 < 10 by omega)
    rw [show i=i-10+10 by omega,show i-10+10+1=i-10+1+10 by omega,
      windPair.last k.last (by omega),windPair.last k.last (by omega)]
    exact q
end Frontier

end Xinghan.Plane
