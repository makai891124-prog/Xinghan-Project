import RimProbeSideHeld

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p y q : Fin 5 → V} {S : Finset V}
variable {f g : V → Hue} {l d e : Hue} {n : ℕ} {B : ℕ → V → Hue} {β : Fin 5 → Bool}

open Xinghan.Ten

variable [Fintype V]
variable {s i j : Fin 5} {r l₁ l₂ : Hue}


def indicatedMoves (H : Hue → Hue → Prop) (a b c : ℤ) : Prop :=
  (a + b > 1 → ¬H q1 q2) ∧ (a + b < 1 → ¬H q0 q3) ∧
  (b + c > 1 → ¬H q2 q3) ∧ (b + c < 1 → ¬H q0 q1) ∧
  (a + c > 2 → ¬H q1 q3) ∧ (a + c < 2 → ¬H q0 q2)

theorem offsetPattern.moves {C : Hue → Hue → ℤ} {H : Hue → Hue → Prop} {a b c : ℤ}
    (h : offsetPattern C a b c) (z : anchoredCosts C H) :
    indicatedMoves H a b c := by
  obtain ⟨l,m,r,s,t,u⟩ := z
  unfold offsetPattern at h
  exact ⟨fun w e => by have := s e;omega,fun w e => by have := r e;omega,
    fun w e => by have := m e;omega,fun w e => by have := l e;omega,
    fun w e => by have := u e;omega,fun w e => by have := t e;omega⟩

theorem indicatedMoves.quiet {H : Hue → Hue → Prop} {a b c : ℤ}
    (h : indicatedMoves H a b c) (e : ∀ i j, i ≠ j → H i j) :
    a = 1 ∧ b = 0 ∧ c = 1 := by
  obtain ⟨l,m,r,s,t,u⟩ := h
  have w := mt l (not_not.mpr (e _ _ (by decide)))
  have w₁ := mt m (not_not.mpr (e _ _ (by decide)))
  have w₂ := mt r (not_not.mpr (e _ _ (by decide)))
  have w₃ := mt s (not_not.mpr (e _ _ (by decide)))
  have w₄ := mt t (not_not.mpr (e _ _ (by decide)))
  have w₅ := mt u (not_not.mpr (e _ _ (by decide)))
  omega

theorem FullFan.locate (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) (n : ℕ) :
    indicatedMoves (noFloat R S x (ringShift p (tickAt (loopTick (n+1)))) (B (n+1)))
      (diskOffset R S x (B n)) (diskOffset R S x (B (n+1))) (diskOffset R S x (B (n+2))) :=
  (h.read_three z b n).moves ((h.rotate_five _).anchored z.toCriticalNet
    (orbit_mem.mp (b (n+1)).1).1 (funext (orbit_mem.mp (b (n+1)).1).2.1))
end Frontier

end Xinghan.Plane
