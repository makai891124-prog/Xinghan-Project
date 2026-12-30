import RimProbePowerLift

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V : Type} {R : V → V → Prop} {x a b c : V} {p : Fin 5 → V} {S : Finset V}
variable {F G : V → Bool} {L : V → ℤ} {A : Fin 5 → V → Bool}

def apartFields (F G : V → Bool) (a b : V) : Prop := F a = F b ∨ G a = G b

def cutPotential (p : Fin 5 → V) (v : V) : ℤ :=
  if v = p 1 then 2 else if v = p 2 then 4 else if v = p 3 then 6 else if v = p 4 then -2 else 0

def cutTurn (F G : V → Bool) (u v : V) : ℤ :=
  if G u = true ∧ G v = true then
    (if F u then 1 else 0) - (if F v then 1 else 0)
  else 0

lemma cutTurn.skew (F G : V → Bool) (u v : V) : cutTurn F G u v = -cutTurn F G v u := by
  unfold cutTurn
  simp only [and_comm]
  split <;> omega

lemma cutTurn.triangle (i : apartFields F G a b) (j : apartFields F G b c)
    (l : apartFields F G c a) : faceLine (cutTurn F G) a b c = 0 := by
  have h : (F a = F b ∧ F b = F c) ∨ (G a = G b ∧ G b = G c) := by
    unfold apartFields at *
    grind
  unfold faceLine cutTurn
  rcases h with h|h
  · rw [h.1,h.2]
    simp
  rw [h.1,h.2]
  split <;> omega

def cutFlow (F G : V → Bool) (x : V) (L : V → ℤ) (a b : V) : ℤ :=
  if a = x ∨ b = x then 0 else 10 * cutTurn F G a b + L b - L a

lemma cutFlow.skew (F G : V → Bool) (x : V) (L : V → ℤ) (a b : V) :
    cutFlow F G x L a b = -cutFlow F G x L b a := by
  unfold cutFlow
  simp only [or_comm,cutTurn.skew F G a b]
  split <;> omega

lemma cutFlow.face (i : a ≠ x) (j : b ≠ x) (l : c ≠ x)
    (u : apartFields F G a b) (v : apartFields F G b c) (w : apartFields F G c a) :
    faceLine (cutFlow F G x L) a b c = 0 := by
  have y := cutTurn.triangle u v w
  unfold faceLine at y ⊢
  simp only [cutFlow,ite_eq_right (not_or_intro i j),ite_eq_right (not_or_intro j l),
    ite_eq_right (not_or_intro l i)]
  omega
end Frontier

end Xinghan.Plane
