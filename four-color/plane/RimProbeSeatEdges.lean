import RimProbeSeatShift

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {M : V → Fin 5 → Prop} {i j k l r : Fin 5} {g d : V → Fin 5}

variable {B : ℕ → V → Hue} {n : ℕ} {q y : Fin 5 → V} {β : Fin 5 → Bool}

lemma rotorAt.odd_change (y : rotorAt B a) (n : ℕ) :
    (B (2*n+3) a = q2 ↔ B (2*(n+1)+3) a ≠ q2) := by
  have e := y (n+1)
  have v := y n
  rw [Nat.mul_succ] at e ⊢
  have f : q0 ≠ q2 := by decide
  have g : q1 ≠ q3 := by decide
  change (B (2*n+2+2) a = q1 ∧ _ ∧ _ ∨ B (2*n+2+2) a = q3 ∧ _ ∧ _) at e
  rcases v with ⟨_,m,k⟩|⟨_,m,k⟩ <;> rcases e with ⟨l,r,_⟩|⟨l,r,_⟩
  · exact (g (l.symm.trans k)).elim
  · rw [m,r]
    decide
  · rw [m,r]
    decide
  exact (g (k.symm.trans l)).elim

theorem rotorAt.odd_ten (y : rotorAt B a) (n : ℕ) :
    (B (2*n+3) a = q2 ↔ B (2*n+3+10) a ≠ q2) := by
  rw [show 2*n+3+10 = 2*(n+5)+3 by omega]
  let Q (m : ℕ) := B (2*m+3) a = q2
  have c (i) : Q i ↔ ¬Q (i+1) := y.odd_change i
  change Q n ↔ ¬Q (n+5)
  rw [c n,c (n+1),c (n+2),c (n+3),c (n+4),not_not,not_not]

def hitsAgain (B : ℕ → V → Hue) (n : ℕ) (a : V) : Prop :=
  (B (2*n+3) a = q2 ↔ B (2*n+3+10) a ≠ q2)

lemma EvenTape.next_to (h : EvenTape R x p M B) (f : fullFork M R x a)
    (e : omitAt R x a b ∨ omitAt R x b a) (n : ℕ) :
    hitsAgain B n b ↔ ¬meetsSlot M b (halfHour (n+1)) := by
  obtain ⟨r,t⟩ := h.apart e (2*n+3)
  have w := (h.apart e (2*n+3+10)).1
  have y := h.odd (n+1) t
  have z := h.odd (n+1+5) t
  rw [show halfHour (n+1+5) = halfHour (n+1) by apply Fin.ext; simp [halfHour],
    show 2*(n+1+5)+1 = 2*n+3+10 by omega] at z
  rw [show 2*(n+1)+1 = 2*n+3 by omega] at y
  have p : B (2*n+3) a = q0 ∨ B (2*n+3) a = q2 :=
    (h.rotor f n).imp (fun m => m.2.1) (fun m => m.2.1)
  have q : B (2*n+3+10) a = q0 ∨ B (2*n+3+10) a = q2 := by
    rw [show 2*n+3+10 = 2*(n+5)+3 by omega]
    exact (h.rotor f (n+5)).imp (fun m => m.2.1) (fun m => m.2.1)
  have xx := (h.rotor f).odd_ten n
  have j : ∀ d : Hue, ¬(d = q1 ∨ d = q3) → d = q0 ∨ d = q2 := by decide
  unfold hitsAgain
  by_cases k : meetsSlot M b (halfHour (n+1))
  · have l := y.mp k
    have m := z.mp k
    have v : q1 ≠ q2 := by decide
    have u : q3 ≠ q2 := by decide
    grind
  have v := j _ (mt y.mpr k)
  have u := j _ (mt z.mpr k)
  have g : q0 ≠ q2 := by decide
  grind
end Frontier

end Xinghan.Plane
