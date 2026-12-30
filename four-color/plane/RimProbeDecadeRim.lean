import RimProbeSeatStar

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {M : V → Fin 5 → Prop} {i j k l r : Fin 5} {g d : V → Fin 5}

variable {B : ℕ → V → Hue} {n : ℕ} {q y : Fin 5 → V} {β : Fin 5 → Bool}

structure Decade (R : V → V → Prop) (x : V) (p : Fin 5 → V)
    (M : V → Fin 5 → Prop) (B : ℕ → V → Hue) : Prop where
  proper : ∀ n, n ≤ 10 → ∀ a b, omitAt R x a b → B n a ≠ B n b
  follows : ∀ n, n < 10 → pulse (B n) (B (n+1)) x
  reads : ∀ n, n ≤ 5 → ∀ a, a ≠ x → (M a (halfHour n) ↔ B (2*n) a = q2)
  rim : ∀ i, solo M (p i) (2-i)
  present : ∀ i, p i ≠ x

lemma Decade.spaced (h : Decade R x p M B) (w : a ≠ x) : spacedMarks M a := by
  intro i l r
  have e := (h.reads i.val (by omega) _ w)
  have f := (h.reads (i.val+1) (by omega) _ w)
  rw [halfHour.of_val] at e
  rw [halfHour.succ,halfHour.of_val,Nat.mul_succ] at f
  have s := (h.follows (2*i.val) (by omega) a w).1.mp (e.mp l)
  have v := (h.follows (2*i.val+1) (by omega) a w).2.mpr (f.mp r)
  exact (by decide : q1 ≠ q3) (s.symm.trans v)

lemma Decade.odd (h : Decade R x p M B) (n : ℕ) (b : n < 5) (w : a ≠ x) :
    meetsSlot M a (halfHour n) ↔ B (2*n+1) a = q1 ∨ B (2*n+1) a = q3 := by
  rw [meetsSlot,← halfHour.succ,h.reads n (by omega) a w,h.reads (n+1) (by omega) a w,Nat.mul_succ]
  exact or_congr (h.follows (2*n) (by omega) a w).1 (h.follows (2*n+1) (by omega) a w).2.symm

lemma Decade.missing (h : Decade R x p M B) (i : Fin 5) (w : a ≠ x)
    (u : ¬meetsSlot M a i) :
    B (2*i.val+1) a = q0 ∨ B (2*i.val+1) a = q2 := by
  have m := h.odd i.val (by omega) w
  rw [halfHour.of_val] at m
  exact (by decide : ∀ c : Hue, ¬(c = q1 ∨ c = q3) → c = q0 ∨ c = q2) _ (mt m.mpr u)

lemma Decade.separate (h : Decade R x p M B) (l : omitAt R x a b) :
    separateMarks M a b := by
  intro i u v
  have y := h.reads i.val (by omega) a l.1
  have z := h.reads i.val (by omega) b l.2.1
  rw [halfHour.of_val] at y z
  exact h.proper (2*i.val) (by omega) a b l ((y.mp u).trans (z.mp v).symm)

theorem Decade.marks (h : Decade R x p M B) : RimMarks M R x p where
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
    have l := h.proper (2*i.val+1) (by omega) _ _ u
    have m := h.proper (2*i.val+1) (by omega) _ _ v
    have r := h.proper (2*i.val+1) (by omega) _ _ w
    grind

lemma Decade.apart (h : Decade R x p M B)
    (e : omitAt R x a b ∨ omitAt R x b a) (n : ℕ) (m : n ≤ 10) :
    B n a ≠ B n b ∧ b ≠ x :=
  e.elim (fun y => ⟨h.proper n m _ _ y,y.2.1⟩) (fun y => ⟨(h.proper n m _ _ y).symm,y.1⟩)
end Frontier

end Xinghan.Plane
