import RimProbeTripleTick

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

theorem FullFan.map_inj (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (a : f ∈ clockRows R x p q β d) (b : g ∈ clockRows R x p q β d)
    (j : clockMap R x p d f = clockMap R x p d g) : f = g := by
  let H := h.joint_views z k
  apply clockChange_inj (allEdges (omitAt R x)) p (loopTick d)
  funext v
  by_cases e : v = x
  · subst v
    exact (((H.clock_step (mem_clock.mp a).1).2 x).1.mp (mem_clock.mp a).2).trans
      (((H.clock_step (mem_clock.mp b).1).2 x).1.mp (mem_clock.mp b).2).symm
  simpa only [clockMap,resetAt,ite_eq_right e] using congrFun j v

def chronicle (R : V → V → Prop) (x : V) (p : Fin 5 → V)
    (f : V → Hue) (n : ℕ) : V → Hue :=
  Nat.rec f (fun i v => clockMap R x p i v) n

theorem FullFan.in_book (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (a : f ∈ clockRows R x p q β 0) (n : ℕ) :
    chronicle R x p f n ∈ clockRows R x p q β n := by
  induction n with
  | zero => exact a
  | succ n ih => exact (h.clock_map z k ih).1

theorem FullFan.book_inj (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (a : f ∈ clockRows R x p q β 0) (b : g ∈ clockRows R x p q β 0) (n : ℕ)
    (e : chronicle R x p f n = chronicle R x p g n) : f = g := by
  induction n with
  | zero => exact e
  | succ n ih => exact ih (h.map_inj z k (h.in_book z k a n) (h.in_book z k b n) e)
end Frontier

end Xinghan.Plane
