import RimProbeSeatTape

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {M : V → Fin 5 → Prop} {i j k l r : Fin 5} {g d : V → Fin 5}

variable {B : ℕ → V → Hue} {n : ℕ} {q y : Fin 5 → V} {β : Fin 5 → Bool}

lemma EvenTape.separate (h : EvenTape R x p M B) (l : omitAt R x a b) :
    separateMarks M a b := by
  intro i u v
  have y := h.reads i.val a l.1
  have z := h.reads i.val b l.2.1
  rw [halfHour.of_val] at y z
  exact h.proper _ a b l ((y.mp u).trans (z.mp v).symm)

theorem EvenTape.marks (h : EvenTape R x p M B) : RimMarks M R x p where
  space := fun _ e => h.spaced e
  rim := h.rim
  present := h.present
  faces := by
    intro a b c u v w
    refine ⟨h.separate u,h.separate v,h.separate w,fun i => ?_⟩
    by_contra! d
    have f := h.missing i u.1 d.1
    have g := h.missing i v.1 d.2.1
    have k := h.missing i w.1 d.2.2
    have l := h.proper (2*i.val+1) _ _ u
    have m := h.proper (2*i.val+1) _ _ v
    have r := h.proper (2*i.val+1) _ _ w
    grind

lemma EvenTape.apart (h : EvenTape R x p M B)
    (e : omitAt R x a b ∨ omitAt R x b a) (n : ℕ) :
    B n a ≠ B n b ∧ b ≠ x :=
  e.elim (fun y => ⟨h.proper n _ _ y,y.2.1⟩) (fun y => ⟨(h.proper n _ _ y).symm,y.1⟩)

lemma EvenTape.centre_zero (h : EvenTape R x p M B) (l : b ≠ x) (n : ℕ)
    (e : forkAt M b (halfHour (n+1))) : B (2*n+2) b = q0 := by
  have y := e.left
  rw [halfHour.succ,add_sub_cancel_right] at y
  have z := e.right
  rw [← halfHour.succ] at z
  have y₁ := (h.follows _ _ l).1.mp ((h.reads n b l).mp y)
  have s := (h.reads (n+1+1) b l).mp z
  rw [Nat.mul_succ,Nat.mul_succ] at s
  have y₂ := (h.follows (2*n+2+1) b l).2.mpr s
  have v := h.follows (2*n+1) b l
  have w := h.follows (2*n+2) b l
  rw [y₁] at v
  rw [y₂] at w
  exact (by decide : ∀ c : Hue, ((q1 = q2 ↔ c = q1) ∧ (q1 = q3 ↔ c = q2)) →
    ((c = q2 ↔ q3 = q1) ∧ (c = q3 ↔ q3 = q2)) → c = q0) _ v w

lemma EvenTape.fork_sides (h : EvenTape R x p M B) (l : fullFork M R x a) (n : ℕ) :
    B (2*n+2) a = q1 ∨ B (2*n+2) a = q3 := by
  obtain ⟨b,e,m⟩ := l.2.2 (halfHour (n+1))
  obtain ⟨r,t⟩ := h.apart e (2*n+2)
  rw [h.centre_zero t _ m] at r
  have v : B (2*n+2) a ≠ q2 := by
    intro y
    rw [← Nat.mul_succ] at y
    exact l.2.1 ⟨_,(h.reads _ _ l.1).mpr y⟩
  exact (by decide : ∀ c : Hue, c ≠ q0 → c ≠ q2 → c = q1 ∨ c = q3) _ r v
end Frontier

end Xinghan.Plane
