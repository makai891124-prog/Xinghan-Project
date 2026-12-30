import RimProbeTripleBook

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

variable {d : ℕ} {N : ℕ → Fin 3 → V → Hue} {u₁ u₂ u₃ : Fin 3}

variable {π : Fin 3 → Fin 3}

variable (A₃ : ThreeTrack R x p q β N)

include A₃

theorem ThreeTrack.run (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ j, JointAt p R x j (q j)) (i : Fin 3) :
    dialRun (holes R x) p (afterJoint q) x β (fun n => N n i) := by
  intro n
  refine ⟨(mem_clock.mp (A₃.mem n i)).1,?_⟩
  change pulse (N n i) (N (n+1) i) x
  rw [A₃.step n i]
  exact (h.clock_map z k (A₃.mem n i)).2

theorem ThreeTrack.tracks (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j)) :
    ∃ σ : Fin 3 → Fin 3, Injective σ ∧ (∀ i, σ i ≠ i) ∧
      ∀ n i, N (n+10) i = N n (σ i) := by
  have e (i) : ∃ j, N 0 j = N 10 i := A₃.cover 0 _ (A₃.mem 10 i)
  choose σ w using e
  refine ⟨σ,fun i j a => A₃.inj 10 ?_,fun i a => ?_,fun n i => ?_⟩
  · rw [← w,← w,a]
  · have s := w i
    rw [a] at s
    apply h.no_ten_offset z (A₃.run h z.toCriticalNet k i) 0
    change agreeTwo (N 10 i) (N 0 i) x
    rw [s]
    exact fun _ _ => ⟨Iff.rfl,Iff.rfl⟩
  induction n with
  | zero => exact (w i).symm
  | succ n ih =>
    rw [show n+1+10 = n+10+1 by omega,A₃.step (n+10),A₃.step n,ih]
    unfold clockMap
    rw [loop_ten]
end Frontier

end Xinghan.Plane
