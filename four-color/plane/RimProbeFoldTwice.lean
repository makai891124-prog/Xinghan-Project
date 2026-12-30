import RimProbeFoldLate

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}


variable {t : Time} {U₀ : V → Stamp} {Q H : ℕ → V → Hue}
variable {m l : ℕ}

def recursTwenty (x : V) (B : ℕ → V → Hue) :=
  ∀ t a, a ≠ x → B (t+20) a = B t a

lemma recursTwenty.mod (g : recursTwenty x B) (d : a ≠ x) (n : ℕ) :
    B (n%20) a = B n a := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases k : n < 20
    · rw [Nat.mod_eq_of_lt k]
    rw [show n%20=(n-20)%20 by omega,ih (n-20) (by omega),←g (n-20) a d]
    rw [Nat.sub_add_cancel (by omega)]

lemma recursTwenty.same (g : recursTwenty x B) (d : a ≠ x) (v : n%20=m%20) :
    B n a = B m a := by
  rw [←g.mod d n,←g.mod d m,v]

lemma passesTwo.at_offset (s : ∀ a b, R a b → R b a)
    (r : markRun R x B) (g : recursTwenty x B)
    (w : passesTwo R x B n m) (u : loopTick n = loopTick m)
    (N : ℕ) : ∃ i : Fin 10, passesTwo R x B (N+i.val) (N+i.val+10) := by
  obtain ⟨a,b,e,l,k⟩ := w
  have t := congrArg Fin.val u
  simp only [loopTick] at t
  have d : n%20 ≠ m%20 := fun v => r.apart n _ _ e
    (l.trans (k.symm.trans (g.same e.2.1 v.symm)))
  let i : Fin 10 := ⟨(n%10+10-N%10)%10,Nat.mod_lt _ (by decide)⟩
  have j : (N+i.val)%10 = n%10 := by simp only [i]; omega
  refine ⟨i,?_⟩
  by_cases p : (N+i.val)%20=n%20
  · exact ⟨a,b,e,(g.same e.1 p).trans l,(g.same e.2.1 (by omega : (N+i.val+10)%20=m%20)).trans k⟩
  exact ⟨b,a,⟨e.2.1,e.1,s _ _ e.2.2⟩,(g.same e.2.1 (by omega : (N+i.val)%20=m%20)).trans k,
    (g.same e.1 (by omega : (N+i.val+10)%20=n%20)).trans l⟩
end Frontier

end Xinghan.Plane
