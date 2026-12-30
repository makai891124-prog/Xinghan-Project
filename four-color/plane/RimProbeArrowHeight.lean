import RimProbeArrowShift

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Relation Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b : V} {p q y : Fin 5 → V} {S : Finset V}
variable {F H B : ℕ → V → Hue} {n : ℕ} {β : Fin 5 → Bool}
variable {A : Time → V → Bool → Hue}
variable {u v w : SlotLit V} {i j : Time} {s d : Bool}

def chartHeight (t : Time) (s : Bool) : ℤ := (t.val : ℤ) + if s then 10 else 0

def litHeight (u : SlotLit V) := chartHeight u.1.1 u.2

lemma litHeight.opposite (u : SlotLit V) :
    (litHeight (flipLit u) - litHeight u) % 20 = 10 := by
  rcases u with ⟨a,_|_⟩ <;> simp [litHeight,flipLit,chartHeight]

lemma chartHeight.forward (t : Time) (s : Bool) :
    (chartHeight (t+1) (advanceLit t s) - chartHeight t s) % 20 = 1 := by
  have w : (t+1).val = if t = 9 then 0 else t.val+1 := by
    revert t
    decide
  unfold chartHeight advanceLit
  rw [w]
  by_cases u : t = 9
  · subst t
    cases s <;> decide
  simp only [ite_eq_right u]
  omega

lemma Coiled.short_step (h : Coiled R x A) (e : onGrid R x A u v) :
    ∃ k : ℤ, -1 ≤ k ∧ k ≤ 1 ∧ (litHeight v - litHeight u - k) % 20 = 0 := by
  obtain a|b := e
  · have c := h.allowed a
    simp only [flipLit,Bool.not_not] at c
    rcases c with ⟨t,r⟩|⟨t,r⟩
    · exact ⟨0,by decide,by decide,by simp [litHeight,t,r]⟩
    refine ⟨1,by decide,by decide,?_⟩
    have w := chartHeight.forward u.1.1 u.2
    rw [t,r] at w
    unfold litHeight
    omega
  have c := h.allowed b
  have y : ∀ i j : Bool, ((!i) = !j) ↔ i = j := by decide
  simp only [flipLit,advanceLit.comm,y] at c
  rcases c with ⟨t,r⟩|⟨t,r⟩
  · exact ⟨0,by decide,by decide,by simp [litHeight,t,r]⟩
  refine ⟨-1,by decide,by decide,?_⟩
  have w := chartHeight.forward v.1.1 v.2
  rw [t,r] at w
  unfold litHeight
  omega
end Frontier

end Xinghan.Plane
