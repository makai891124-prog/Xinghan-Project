import RimProbeFoldWeight

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe Xinghan.Ten
variable {V : Type} {R : V → V → Prop} {x a b c v w : V} {p q y : Fin 5 → V}
variable {S K U W : Finset V} {f g : V → Hue} {β : Fin 5 → Bool}
variable {B : ℕ → V → Hue} {n : ℕ}


variable {t : Time} {U₀ : V → Stamp} {Q H : ℕ → V → Hue}
variable {N m j : ℕ} {i : Fin 5}

def quarterBeat (B : ℕ → V → Hue) (a : V) (N : ℕ) :=
  ∀ j : ℕ, B (N+4*j) a = q2

def arcPitch (B : ℕ → V → Hue) (a : V) (N j : ℕ) : ℕ :=
  if B (N+4*j+2) a = q2 then 1 else 0

def arcEcho (B : ℕ → V → Hue) (b c : V) (N j : ℕ) : ℕ :=
  if (B (N+4*j+1) b = q2 ∧ B (N+4*j+11) c = q2) ∨
      (B (N+4*j+1) c = q2 ∧ B (N+4*j+11) b = q2) then 1 else 0

def startsHand (B : ℕ → V → Hue) (b c : V) (N j : ℕ) :=
  B (N+4*j+1) b = q2 ∧ B (N+4*j+3) c = q2

lemma quarterBeat.vacant (q : quarterBeat B a N) (r : markRun R x B)
    (e : a ≠ x) (j : ℕ) : ¬soonAt B a (N+4*j+1) := by
  have m := r.sparse e (q j)
  intro l
  rcases l with l|l|l
  · exact m.1 l
  · exact m.2 l
  have t := (r.sparse e l).1
  rw [show N+4*j+1+2+1=N+4*(j+1) by omega] at t
  exact t (q _)

lemma quarterBeat.side (q : quarterBeat B a N) (r : markRun R x B)
    (e : omitAt R x a b) (k : arcPitch B b N j = 0) :
    B (N+4*j+1) b = q2 ∨ B (N+4*j+3) b = q2 := by
  have l := (r.meet e (N+4*j+1)).resolve_left (q.vacant r e.1 j)
  rcases l with l|l|l
  · exact .inl l
  · unfold arcPitch at k
    rw [ite_eq_left l] at k
    contradiction
  exact .inr l
end Frontier

end Xinghan.Plane
