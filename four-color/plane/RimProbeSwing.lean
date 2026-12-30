import RimProbeDecadeReturn

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {M : V → Fin 5 → Prop} {i j k l r : Fin 5} {g d : V → Fin 5}

variable {B : ℕ → V → Hue} {n : ℕ} {q y : Fin 5 → V} {β : Fin 5 → Bool}

def overTen (B : ℕ → V → Hue) (n : ℕ) (v : V) (r s : Hue) :=
  B (2*n+4) v = r ∧ B (2*n+4+10) v = s

def trades (B : ℕ → V → Hue) (n : ℕ) (v : V) (r s : Hue) :=
  overTen B n v r s ∨ overTen B n v s r

lemma EvenTape.region (h : EvenTape R x p M B) (n : ℕ) (i : a ≠ x) :
    (B (2*n+4) a = q2 ↔ B (2*n+4+10) a = q2) := by
  rw [show 2*n+4 = 2*(n+2) by omega,show 2*(n+2)+10 = 2*(n+2+5) by omega,
    ←h.reads _ _ i,←h.reads _ _ i,
    show halfHour (n+2+5) = halfHour (n+2) by apply Fin.ext; simp [halfHour]]

lemma EvenTape.lag (h : EvenTape R x p M B) (n : ℕ) (i : a ≠ x) :
    hitsAgain B n a ↔ (B (2*n+4) a = q1 ↔ B (2*n+4+10) a ≠ q1) := by
  unfold hitsAgain Ne
  rw [(h.follows _ a i).1,(h.follows _ a i).1,
      show 2*n+3+10+1 = 2*n+4+10 by omega]

lemma EvenTape.lead (h : EvenTape R x p M B) (n : ℕ) (i : a ≠ x) :
    hitsAgain B (n+1) a ↔ (B (2*n+4) a = q3 ↔ B (2*n+4+10) a ≠ q3) := by
  unfold hitsAgain Ne
  rw [(h.follows _ a i).2,(h.follows _ a i).2,show 2*(n+1)+3 = 2*n+4+1 by omega,
    show 2*n+4+1+10 = 2*n+4+10+1 by omega]

theorem EvenTape.trade (h : EvenTape R x p M B) (n : ℕ) (i : a ≠ x) :
    (hitsAgain B n a ∧ hitsAgain B (n+1) a ↔ trades B n a q1 q3) ∧
    (hitsAgain B n a ∧ ¬hitsAgain B (n+1) a ↔ trades B n a q1 q0) ∧
    (¬hitsAgain B n a ∧ hitsAgain B (n+1) a ↔ trades B n a q3 q0) ∧
    (¬hitsAgain B n a ∧ ¬hitsAgain B (n+1) a ↔ B (2*n+4) a = B (2*n+4+10) a) := by
  rw [h.lag _ i,h.lead _ i]
  have r := h.region n i
  unfold trades overTen
  generalize B (2*n+4) a = l, B (2*n+4+10) a = w at *
  have four : ∀ v : Hue, v = q0 ∨ v = q1 ∨ v = q2 ∨ v = q3 := by decide
  have u : q0 ≠ q1 ∧ q0 ≠ q2 ∧ q0 ≠ q3 ∧ q1 ≠ q2 ∧ q1 ≠ q3 ∧ q2 ≠ q3 := by decide
  have d := four l
  have e := four w
  grind
end Frontier

end Xinghan.Plane
