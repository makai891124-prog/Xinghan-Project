import RimProbeArrowBind

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Relation Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b : V} {p q y : Fin 5 → V} {S : Finset V}
variable {F H B : ℕ → V → Hue} {n : ℕ} {β : Fin 5 → Bool}
variable {A : Time → V → Bool → Hue}
variable {u v w : SlotLit V} {i j : Time} {s d : Bool}

def advanceLit (t : Time) (s : Bool) : Bool := if t = 9 then !s else s

structure Coiled (R : V → V → Prop) (x : V) (A : Time → V → Bool → Hue) : Prop where
  proper : ∀ t a b s, omitAt R x a b → A t a s ≠ A t b s
  time : ∀ t a s, a ≠ x → tonePair (A t a s) (A (t+1) a (advanceLit t s))

lemma advanceLit.comm (t : Time) (s : Bool) :
    advanceLit t (!s) = !advanceLit t s := by
  unfold advanceLit
  split <;> rfl

lemma Coiled.allowed (h : Coiled R x A) (e : clashFrom R x A u v) :
    (u.1.1 = v.1.1 ∧ u.2 = !v.2) ∨
      (u.1.1+1 = v.1.1 ∧ advanceLit u.1.1 u.2 = !v.2) := by
  have b := (by decide : ∀ i j : Bool, i ≠ j → i = !j)
  rcases u with ⟨⟨i,a⟩,s⟩
  rcases v with ⟨⟨j,b₀⟩,d⟩
  simp only [clashFrom,readLit] at e ⊢
  rcases e with ⟨rfl,t,k⟩|⟨rfl,rfl,t,k⟩
  · left
    exact ⟨rfl,b _ _ (fun e => h.proper i a b₀ s t (by rwa [←e] at k))⟩
  right
  exact ⟨rfl,b _ _ (fun e => k (by rw [←e];exact h.time i a s t))⟩

lemma Coiled.moves (h : Coiled R x A) (e : clashFrom R x A u v) :
    readLit A u ≠ readLit A (flipLit u) ∧ readLit A v ≠ readLit A (flipLit v) := by
  have w := h.allowed e
  rcases u with ⟨⟨i,a⟩,s⟩
  rcases v with ⟨⟨j,b⟩,d⟩
  simp only [clashFrom,readLit,flipLit] at e w ⊢
  rcases e with ⟨rfl,t,k⟩|⟨rfl,rfl,t,k⟩
  · have r : s = !d := w.resolve_right (fun j => by
      exact (by decide : ∀ u : Time, u+1 ≠ u) i j.1) |>.2
    subst s
    simp only [Bool.not_not]
    exact ⟨fun m => h.proper i a b d t (m.symm.trans k),
      fun m => h.proper i a b (!d) t (k.trans m)⟩
  have r : advanceLit i s = !d := w.resolve_left (fun j => by
    exact (by decide : ∀ u : Time, u+1 ≠ u) i j.1.symm) |>.2
  have p := h.time i a s t
  have q := h.time i a (!s) t
  rw [r] at p
  rw [advanceLit.comm,r,Bool.not_not] at q
  exact ⟨fun m => k (by rw [m]; exact q),fun m => k (by rw [m]; exact p)⟩
end Frontier

end Xinghan.Plane
