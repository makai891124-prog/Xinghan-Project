import RimProbeDecadeRim

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {M : V → Fin 5 → Prop} {i j k l r : Fin 5} {g d : V → Fin 5}

variable {B : ℕ → V → Hue} {n : ℕ} {q y : Fin 5 → V} {β : Fin 5 → Bool}

lemma Decade.centre_zero (h : Decade R x p M B) (l : b ≠ x) (n : ℕ) (m : n < 4)
    (e : forkAt M b (halfHour (n+1))) : B (2*n+2) b = q0 := by
  have y := e.left
  rw [halfHour.succ,add_sub_cancel_right] at y
  have z := e.right
  rw [← halfHour.succ] at z
  have y₁ := (h.follows (2*n) (by omega) _ l).1.mp ((h.reads n (by omega) b l).mp y)
  have s := (h.reads (n+1+1) (by omega) b l).mp z
  rw [Nat.mul_succ,Nat.mul_succ] at s
  have y₂ := (h.follows (2*n+2+1) (by omega) b l).2.mpr s
  have v := h.follows (2*n+1) (by omega) b l
  have w := h.follows (2*n+2) (by omega) b l
  rw [y₁] at v
  rw [y₂] at w
  exact (by decide : ∀ c : Hue, ((q1 = q2 ↔ c = q1) ∧ (q1 = q3 ↔ c = q2)) →
    ((c = q2 ↔ q3 = q1) ∧ (c = q3 ↔ q3 = q2)) → c = q0) _ v w

lemma Decade.fork_sides (h : Decade R x p M B) (l : fullFork M R x a) (n : ℕ) (m : n < 4) :
    B (2*n+2) a = q1 ∨ B (2*n+2) a = q3 := by
  obtain ⟨b,e,u⟩ := l.2.2 (halfHour (n+1))
  obtain ⟨r,t⟩ := h.apart e (2*n+2) (by omega)
  rw [h.centre_zero t n m u] at r
  have v : B (2*n+2) a ≠ q2 := by
    intro y
    rw [← Nat.mul_succ] at y
    exact l.2.1 ⟨_,(h.reads (n+1) (by omega) _ l.1).mpr y⟩
  exact (by decide : ∀ c : Hue, c ≠ q0 → c ≠ q2 → c = q1 ∨ c = q3) _ r v

lemma Decade.alternates (h : Decade R x p M B) (d : fullFork M R x a)
    (n : ℕ) (v : n < 4) :
    B (2*n+1) a = q2 ↔ B (2*(n+1)+1) a ≠ q2 := by
  have u := (h.follows (2*n+1) (by omega) a d.1).1
  have w := (h.follows (2*n+2) (by omega) a d.1).2
  rw [Nat.mul_succ]
  rw [u,Ne,← w]
  have d := h.fork_sides d n v
  exact (by decide : ∀ q : Hue, q = q1 ∨ q = q3 → (q = q1 ↔ ¬q = q3)) _ d

lemma Decade.odd_ends (h : Decade R x p M B) (d : fullFork M R x a) :
    B 1 a = B 9 a ∧ (B 1 a = q2 ∨ B 1 a = q0) := by
  have r (j : Fin 5) := h.missing j d.1 (dark_miss d.2.1 j)
  have m : B 1 a = q2 ↔ B 9 a = q2 := by
    let P (n : ℕ) := B (2*n+1) a = q2
    have w (i : ℕ) (l : i < 4) : P i ↔ ¬P (i+1) := h.alternates d i l
    change P 0 ↔ P 4
    rw [w 0 (by decide),w 1 (by decide),w 2 (by decide),w 3 (by decide),not_not,not_not]
  exact (by decide : ∀ a b : Hue, a = q0 ∨ a = q2 → b = q0 ∨ b = q2 →
    (a = q2 ↔ b = q2) → a = b ∧ (a = q2 ∨ a = q0)) (B 1 a) (B 9 a) (r 0) (r 4) m
end Frontier

end Xinghan.Plane
