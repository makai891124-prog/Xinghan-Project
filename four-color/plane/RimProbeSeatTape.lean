import RimProbeSeatLock

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {M : V → Fin 5 → Prop} {i j k l r : Fin 5} {g d : V → Fin 5}

variable {B : ℕ → V → Hue} {n : ℕ} {q y : Fin 5 → V} {β : Fin 5 → Bool}

def fullFork (M : V → Fin 5 → Prop) (R : V → V → Prop) (x a : V) :=
  a ≠ x ∧ ¬lit M a ∧
  ∀ i, ∃ b, (omitAt R x a b ∨ omitAt R x b a) ∧ forkAt M b i

lemma locked.complete (h : locked M R x a) : fullFork M R x a := by
  refine ⟨h.1,h.2.1,fun i => ?_⟩
  by_contra n
  exact h.2.2 i (fun b w d => n ⟨b,w,d⟩)

def halfHour (n : ℕ) : Fin 5 := ⟨n%5,Nat.mod_lt _ (by decide)⟩

lemma halfHour.of_val (i : Fin 5) : halfHour i.val = i := by
  apply Fin.ext
  simp [halfHour]

lemma halfHour.succ (n : ℕ) : halfHour (n+1) = halfHour n+1 := by
  apply Fin.ext
  simp only [halfHour,Fin.val_add,Fin.val_one]
  omega

structure EvenTape (R : V → V → Prop) (x : V) (p : Fin 5 → V)
    (M : V → Fin 5 → Prop) (B : ℕ → V → Hue) : Prop where
  proper : ∀ n a b, omitAt R x a b → B n a ≠ B n b
  follows : ∀ n, pulse (B n) (B (n+1)) x
  reads : ∀ n a, a ≠ x → (M a (halfHour n) ↔ B (2*n) a = q2)
  rim : ∀ i, solo M (p i) (2-i)
  present : ∀ i, p i ≠ x

lemma EvenTape.spaced (h : EvenTape R x p M B) (w : a ≠ x) : spacedMarks M a := by
  intro i l r
  have e := (h.reads i.val _ w)
  have f := (h.reads (i.val+1) _ w)
  rw [halfHour.of_val] at e
  rw [halfHour.succ,halfHour.of_val,Nat.mul_succ] at f
  have s := (h.follows _ a w).1.mp (e.mp l)
  have v := (h.follows (2*i.val+1) a w).2.mpr (f.mp r)
  exact (by decide : q1 ≠ q3) (s.symm.trans v)

lemma EvenTape.odd (h : EvenTape R x p M B) (n : ℕ) (w : a ≠ x) :
    meetsSlot M a (halfHour n) ↔ B (2*n+1) a = q1 ∨ B (2*n+1) a = q3 := by
  rw [meetsSlot,← halfHour.succ,h.reads n a w,h.reads (n+1) a w,Nat.mul_succ]
  exact or_congr (h.follows _ a w).1 (h.follows (2*n+1) a w).2.symm

lemma EvenTape.missing (h : EvenTape R x p M B) (i : Fin 5) (w : a ≠ x)
    (u : ¬meetsSlot M a i) :
    B (2*i.val+1) a = q0 ∨ B (2*i.val+1) a = q2 := by
  have m := h.odd i.val w
  rw [halfHour.of_val] at m
  exact (by decide : ∀ c : Hue, ¬(c = q1 ∨ c = q3) → c = q0 ∨ c = q2) _ (mt m.mpr u)
end Frontier

end Xinghan.Plane
