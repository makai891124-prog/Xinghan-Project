import RimProbeDialTwice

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

variable [Fintype V] {B : ℕ → V → Hue}

lemma loop_ten (n : ℕ) : loopTick (n+10) = loopTick n := by
  apply Fin.ext
  simp [loopTick]

lemma tick_translate (n : ℕ) (t : Time) :
    tickAt (loopTick (n+t.val)) = tickAt (loopTick n) + tickAt t := by
  have u : loopTick (n+t.val) = loopTick n + t := by
    apply Fin.ext
    simp only [loopTick, Fin.val_add]
    omega
  rw [u]
  exact (by decide : ∀ s t : Time, tickAt (s+t) = tickAt s + tickAt t) _ _

theorem FullFan.no_ten_offset (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) (n : ℕ) :
    ¬agreeTwo (B (n+10)) (B n) x := by
  intro e
  let A := fun t : Time => B (n+t.val)
  apply (h.rotate_five (tickAt (loopTick n))).no_ten_loop z (A:=A)
  · exact fun t => (orbit_mem.mp (b (n+t.val)).1).1
  · intro t
    funext i
    have a := (orbit_mem.mp (b (n+t.val)).1).2.1 i
    rw [tick_translate,add_assoc] at a
    exact a
  intro t
  by_cases q : t = 9
  · subst t
    exact pulse_end (b (n+9)).2 e
  have m : (t+1).val = t.val+1 := (by decide : ∀ t : Time, t ≠ 9 →
    (t+1).val = t.val+1) _ q
  unfold A
  rw [m,← Nat.add_assoc n t.val 1]
  exact (b _).2
end Frontier

end Xinghan.Plane
