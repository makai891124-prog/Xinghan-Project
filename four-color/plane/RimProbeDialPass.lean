import RimProbeDialRing

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Kempe
variable {V : Type} {E : Finset (V × V)} {T : Tables V} {p : Fin 5 → V}
variable {w₁ w₂ w₃ : Fin 5 → Hue} {f : V → Hue} {v : V}

variable {u : Fin 6 → V} {y q : Fin 5 → V} {β : Fin 5 → Bool} {s r i : Fin 5}
variable {R L : V → V → Prop} {x a b w n : V} {S K : Finset V} {g : V → Hue}

variable {j : Fin 5} {c d : Bool}


variable {U W J : Finset V}

variable {l r₀ : Hue}

variable {γ δ η : Fin 5 → Bool}

open Xinghan.Ten
variable {J : V → Stamp} {A : Time → V → Hue}

def beatAt (β : Fin 5 → Bool) (t : Time) : Fin 5 → Bool :=
  if t.val % 2 = 0 then β else oppositeBits β

def timed (T : Tables V) (p y : Fin 5 → V) (β : Fin 5 → Bool) (t : Time) :=
  orbitRows T p y (tickAt t) (beatAt β t)

lemma tick_step : ∀ t, tickAt (t+1) = tickAt t + 2 := by decide

lemma beat_step (β : Fin 5 → Bool) (t : Time) :
    beatAt β (t+1) = oppositeBits (beatAt β t) := by
  funext j
  have e : ∀ t : Time, ∀ b : Bool,
      (if (t+1).val % 2 = 0 then b else !b) = !(if t.val % 2 = 0 then b else !b) := by decide
  simpa only [beatAt,oppositeBits,ite_apply] using e t (β j)

theorem FiveViews.pass_tick (h : FiveViews E p y T) (t : Time)
    (r : f ∈ timed T p y β t) (x : V) :
    ∃ g ∈ timed T p y β (t+1), pulse f g x := by
  obtain ⟨a,c,_⟩ := orbit_mem.mp r
  have w : f ∘ ringShift p (tickAt t) = lockB := funext c
  obtain ⟨g,m,k,b⟩ := (h.sealed _).preserve_two a w
  refine ⟨backName ∘ g,?_,fun v _ => ?_⟩
  · rw [timed,tick_step,beat_step]
    exact h.step_bits r m k b
  exact (by unfold keepsLast;decide : ∀ a b : Hue, keepsLast a b →
    (a = q2 ↔ backName b = q1) ∧ (a = q3 ↔ backName b = q2)) _ _ (b v)

end Frontier

end Xinghan.Plane
