import RimProbeDialRun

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

theorem FullFan.no_return_two (h : FullFan R x p) (z : MaximalNet R S)
    (b : dialRun (holes R x) p y x β B) : ¬agreeTwo (B 10) (B 0) x := by
  intro e
  let A := fun t : Time => B t.val
  have u (t : Time) : A t ∈ timed (holes R x) p y β t := by
    have s := (b t.val).1
    have v : loopTick t.val = t := by apply Fin.ext; simp [loopTick]
    rwa [v] at s
  apply h.no_ten_loop z (A:=A)
  · exact fun t => (orbit_mem.mp (u t)).1
  · exact fun t => funext (orbit_mem.mp (u t)).2.1
  intro t
  by_cases q : t = 9
  · subst t
    exact pulse_end (b 9).2 e
  have m : (t+1).val = t.val+1 := (by decide : ∀ t : Time, t ≠ 9 →
    (t+1).val = t.val+1) _ q
  unfold A
  rw [m]
  exact (b t.val).2

theorem FullFan.two_witnesses (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j)) (u : f ∈ orbitRows (holes R x) p (afterJoint q) 0 β) :
    ∃ g ∈ orbitRows (holes R x) p (afterJoint q) 0 β, ¬agreeTwo g f x := by
  obtain ⟨B,r,b⟩ := (h.joint_views z.toCriticalNet k).run_start u x
  subst f
  refine ⟨B 10,?_,h.no_return_two z b⟩
  exact (b 10).1

end Frontier

end Xinghan.Plane
