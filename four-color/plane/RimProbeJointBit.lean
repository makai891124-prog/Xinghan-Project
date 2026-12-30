import RimProbeJointAlternate

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {F G : V → Bool} {L : V → ℤ} {A : Fin 5 → V → Bool}
open Xinghan.Ten Kempe
variable {y : Fin 5 → V} {β : Fin 5 → Bool} {B : ℕ → V → Hue}

def firstWindow (B : ℕ → V → Hue) (n : ℕ) (t : Fin 5) (v : V) := (B (n+t.val) v).1

lemma tick_short (n : ℕ) (t : Fin 5) :
    tickAt (loopTick (n+t.val)) = tickAt (loopTick n) + 2*t := by
  let u : Time := ⟨t.val,by omega⟩
  have d : tickAt u = 2*t := by
    change tickAt (⟨t.val, _⟩ : Time) = _
    match t with
    | 0 | 1 | 2 | 3 | 4 => rfl
  rw [← d]
  exact tick_translate n u

lemma first_on_rim : ∀ i j : Fin 5,
    ((lockB (j-2*i)).1 ^^ (lockB (j+1-2*i)).1) = decide (j ≠ 2*i) := by decide

lemma two_pulses : ∀ a b c d : Hue,
    ((a = q2 ↔ c = q1) ∧ (a = q3 ↔ c = q2)) →
    ((b = q2 ↔ d = q1) ∧ (b = q3 ↔ d = q2)) →
    a ≠ b → c ≠ d → ((a.1 ^^ b.1) = true ∨ (c.1 ^^ d.1) = true) := by
  intro a b c d k l m n
  by_cases h : a.1 = b.1
  · right
    have y (r s : Hue) (t : (r = q2 ↔ s = q1) ∧ (r = q3 ↔ s = q2)) :
        (r.1 = true → s = if r.2 then q2 else q1) ∧
        (r.1 = false → s = q0 ∨ s = q3) := by
      revert r s t
      decide
    cases e : a.1 with
    | true =>
      rw [(y _ _ k).1 e,(y _ _ l).1 (h.symm.trans e)]
      have r : a.2 ≠ b.2 := fun g => m (Prod.ext h g)
      exact (by decide : ∀ s t : Bool, s ≠ t →
        ((if s then q2 else q1).1 ^^ (if t then q2 else q1).1) = true) _ _ r
    | false =>
      rcases (y _ _ k).2 e with rfl|rfl <;>
        rcases (y _ _ l).2 (h.symm.trans e) with rfl|rfl <;> first | rfl | contradiction
  exact .inl ((by decide : ∀ s t : Bool, s ≠ t → (s ^^ t) = true) _ _ h)
end Frontier

end Xinghan.Plane
