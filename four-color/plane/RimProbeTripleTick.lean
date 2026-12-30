import RimProbeTripleMove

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

variable {B : ℕ → V → Hue}
variable {c₀ : Hue}

variable {t : Time} {b₀ : Hue}

variable [Fintype V]

def clockRows (R : V → V → Prop) (x : V) (p q : Fin 5 → V) (β : Fin 5 → Bool) (n : ℕ) :=
  (timed (holes R x) p (afterJoint q) β (loopTick n)).filter (fun f => f x = q2)

def clockMap (R : V → V → Prop) (x : V) (p : Fin 5 → V) (n : ℕ) (f : V → Hue) :=
  resetAt (clockChange (allEdges (omitAt R x)) p (loopTick n) f) x q2

variable {d : ℕ}

lemma mem_clock :
    f ∈ clockRows R x p q β d ↔
    f ∈ timed (holes R x) p (afterJoint q) β (loopTick d) ∧ f x = q2 :=
  Finset.mem_filter

theorem FullFan.clock_size (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ j, JointAt p R x j (q j)) (β : Fin 5 → Bool) (n : ℕ) :
    4 * ((clockRows R x p q β n).card:ℤ) =
    viewMass (holes R x) p (afterJoint q) β := by
  let O := timed (holes R x) p (afterJoint q) β (loopTick n)
  have a : ∀ f ∈ O, ∀ c : Hue, resetAt f x c ∈ O := fun _ r c => h.reset_label z k r c
  have u := free_slot_four a
  rw [free_slot_equal a q0 q2] at u
  have y := h.joint_views z k
  have v : (O.card:ℤ) = viewMass (holes R x) p (afterJoint q) β :=
    (y.mass _ _).trans (y.beat_mass _ _)
  rw [u,Nat.cast_mul,Nat.cast_ofNat] at v
  exact v

theorem FullFan.clock_map (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (a : f ∈ clockRows R x p q β d) :
    clockMap R x p d f ∈ clockRows R x p q β (d+1) ∧ pulse f (clockMap R x p d f) x := by
  have v := (h.joint_views z k).clock_step (mem_clock.mp a).1
  refine ⟨mem_clock.mpr ⟨?_,by simp [clockMap,resetAt]⟩,fun i u => ?_⟩
  · rw [tick_succ]
    exact h.reset_label z k v.1 _
  simpa only [clockMap,resetAt,ite_eq_right u] using v.2 i
end Frontier

end Xinghan.Plane
