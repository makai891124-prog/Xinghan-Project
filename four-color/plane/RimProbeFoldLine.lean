import RimProbeFoldDisk

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}


variable {t : Time} {U₀ : V → Stamp} {Q H : ℕ → V → Hue}

def secondMark (B : ℕ → V → Hue) (v : V) (i : Time) :=
  ∃ n, loopTick n = i ∧ B n v = q2

def soonAt (B : ℕ → V → Hue) (a : V) (n : ℕ) :=
  B n a = q2 ∨ B (n+1) a = q2 ∨ B (n+2) a = q2

structure markRun (R : V → V → Prop) (x : V) (B : ℕ → V → Hue) : Prop where
  apart : ∀ n a b, omitAt R x a b → B n a ≠ B n b
  time : ∀ n, pulse (B n) (B (n+1)) x

lemma loopJump (n : ℕ) (t : Time) : loopTick (n+t.val) = loopTick n + t := by
  apply Fin.ext
  simp only [loopTick, Fin.val_add]
  omega

lemma markRun.sparse (e : markRun R x B) (d : a ≠ x) (u : B n a = q2) :
    B (n+1) a ≠ q2 ∧ B (n+2) a ≠ q2 := by
  have g := (e.time n a d).1.mp u
  exact ⟨fun t => (by decide : q1 ≠ q2) (g.symm.trans t),
    fun t => (by decide : q1 ≠ q3) (g.symm.trans ((e.time (n+1) a d).2.mpr t))⟩

lemma markRun.zero (e : markRun R x B) (d : a ≠ x) (u : ¬soonAt B a n) :
    B (n+1) a = q0 := by
  apply ink_zero
  · exact fun r => u (.inr (.inl r))
  · exact fun r => u (.inr (.inr ((e.time (n+1) a d).2.mp r)))
  exact fun r => u (.inl ((e.time n a d).1.mpr r))

lemma markRun.meet (e : markRun R x B) (u : omitAt R x a b) (n : ℕ) :
    soonAt B a n ∨ soonAt B b n := by
  by_contra! g
  exact e.apart (n+1) _ _ u ((e.zero u.1 g.1).trans (e.zero u.2.1 g.2).symm)

lemma soonAt.fold (e : soonAt B a n) : recent (secondMark B a) (loopTick n) := by
  rcases e with u|u|u
  · exact .inl ⟨n,rfl,u⟩
  · exact .inr (.inl ⟨n+1,tick_succ _,u⟩)
  exact .inr (.inr ⟨n+2,loopJump n 2,u⟩)
end Frontier

end Xinghan.Plane
