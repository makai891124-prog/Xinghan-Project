import RimProbeTripleIdentify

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

theorem ThreeTrack.sync
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (n : ℕ) (i j : Fin 3) :
    (sameInk N x n q2 i j ↔ sameInk N x (n+1) q1 i j) ∧
    (sameInk N x n q3 i j ↔ sameInk N x (n+1) q2 i j) := by
  have b (i : Fin 3) : pulse (N n i) (N (n+1) i) x :=
    ((A₃.run h z.toCriticalNet k i) n).2
  constructor
  · constructor
    · exact fun e v w => (b i v w).1.symm.trans ((e v w).trans (b j v w).1)
    exact fun e v w => (b i v w).1.trans ((e v w).trans (b j v w).1.symm)
  constructor
  · exact fun e v w => (b i v w).2.symm.trans ((e v w).trans (b j v w).2)
  exact fun e v w => (b i v w).2.trans ((e v w).trans (b j v w).2.symm)

theorem ThreeTrack.identify_last
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (n : ℕ) (l : sameInk N x n q2 u₁ u₂) (r : sameInk N x n q3 u₁ u₂) :
    u₁ = u₂ :=
  let s := A₃.sync h z k n u₁ u₂
  A₃.identify h z k (n+1) (s.1.mp l) (s.2.mp r)

lemma ThreeTrack.row (n : ℕ) (i : Fin 3) : N n i ∈ holes R x :=
  (orbit_mem.mp (mem_clock.mp (A₃.mem n i)).1).1

lemma ThreeTrack.blank (n : ℕ) (i : Fin 3) : N n i x = q2 :=
  (mem_clock.mp (A₃.mem n i)).2
end Frontier

end Xinghan.Plane
