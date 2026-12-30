import RimProbeTripleSum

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



variable {d : ℕ} {N : ℕ → Fin 3 → V → Hue} {u₁ u₂ u₃ : Fin 3}

variable {π : Fin 3 → Fin 3}

def combineRows (f g h : V → Hue) : V → Hue := fun a => inkSum (f a) (g a) (h a)

variable [Fintype V] {w₀ : V → Hue}

theorem clock_closed_sum (a : f ∈ clockRows R x p q β d) (b : g ∈ clockRows R x p q β d)
    (c : w₀ ∈ clockRows R x p q β d)
    (u : ∀ v, v ≠ x → steadyInk (f v) (g v)) (w : ∀ v, v ≠ x → steadyInk (f v) (w₀ v)) :
    combineRows f g w₀ ∈ clockRows R x p q β d := by
  obtain ⟨l,t⟩ := mem_clock.mp a
  obtain ⟨m,y⟩ := mem_clock.mp b
  obtain ⟨n,z⟩ := mem_clock.mp c
  refine mem_clock.mpr ⟨orbit_mem.mpr ⟨rim_rows.mpr ?_,?_,?_⟩,?_⟩
  · intro i j e
    exact inkSum_ne (u i e.1) (w i e.1) (u j e.2.1) (w j e.2.1)
      (rim_rows.mp (orbit_mem.mp l).1 e) (rim_rows.mp (orbit_mem.mp m).1 e)
      (rim_rows.mp (orbit_mem.mp n).1 e)
  · intro i
    rw [combineRows,(orbit_mem.mp l).2.1 i,(orbit_mem.mp m).2.1 i,
      (orbit_mem.mp n).2.1 i,sum_three]
  · intro i
    rw [combineRows,(orbit_mem.mp l).2.2 i,(orbit_mem.mp m).2.2 i,
      (orbit_mem.mp n).2.2 i,sum_three]
  rw [combineRows,t,y,z,sum_three]
variable (A₃ : ThreeTrack R x p q β N)
include A₃

theorem ThreeTrack.fourth (n : ℕ) (l : allInk N x n q1) (r : allInk N x n q3) : False := by
  have a (i j : Fin 3) (v) (b : v ≠ x) : steadyInk (N n i v) (N n j v) :=
    steady_by_two _ _ (l i j v b) (r i j v b)
  obtain ⟨i,e⟩ := A₃.cover n _ (clock_closed_sum (A₃.mem n 0) (A₃.mem n 1)
    (A₃.mem n 2) (a _ _) (a _ _))
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl|rfl|rfl
  · exact (by decide : (1:Fin 3) ≠ 2)
      (A₃.inj n (funext fun v => sum_a _ _ _ (congrFun e v)))
  · exact (by decide : (0:Fin 3) ≠ 2)
      (A₃.inj n (funext fun v => sum_b _ _ _ (congrFun e v)))
  exact (by decide : (0:Fin 3) ≠ 1)
    (A₃.inj n (funext fun v => sum_c _ _ _ (congrFun e v)))

omit A₃ in
theorem FullFan.no_three_rows
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β) :
    viewMass (holes R x) p (afterJoint q) β ≠ 12 := by
  intro d
  obtain ⟨N,D⟩ := h.three_track z.toCriticalNet k d
  obtain ⟨n,l,r⟩ := D.two_fixed h z k c
  exact D.fourth n l r
end Frontier

end Xinghan.Plane
