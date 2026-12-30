import RimProbeTripleMate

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

theorem ThreeTrack.cross
    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (n : ℕ) (u : Fin 3) :
    neighbourRow N S x n u q3 q1 ∨ neighbourRow N S x (n+1) u q1 q3 := by
  let s := tickAt (loopTick n)
  let E := allEdges (omitAt R x)
  let g := sideMove E (ringShift p s) (inSide (2:Fin 5) 4) (N n u)
  have a := (mem_clock.mp (A₃.mem n u)).1
  have H := h.joint_views z.toCriticalNet k
  have w : (N n u) ∘ ringShift p s = lockB := funext (orbit_mem.mp a).2.1
  obtain ⟨r,o,l⟩ := (H.sealed s).actual_move (A₃.row n u) w
  have D : backName ∘ g ∈ timed (holes R x) p (afterJoint q) β (loopTick (n+1)) := by
    rw [tick_succ]
    exact (H.clock_step a).1
  have e : sameAway x (backName ∘ g) (N (n+1) u) := by
    intro i b
    rw [A₃.step,clockMap,resetAt,ite_eq_right b]
    rfl
  have f := (h.rotate_five s)
  have L := joint_shift k s
  rcases f.cross_choice z.toCriticalNet (A₃.row n u) r w o l with v|v|v|v
  · have d := f.pair_site z.toCriticalNet L (A₃.row n u) w (by decide) v (i:=4)
      (by unfold shield Two;decide) (c₀:=q3) (b₀:=q1) (by decide) (by decide) (by decide) (by decide)
    exact .inl (A₃.find_mate h z k c n u a (fun _ _ => rfl) d.shift (.inr rfl))
  · have d := f.pair_site z.toCriticalNet L (A₃.row n u) w (by decide) v (i:=3)
      (by unfold shield Two;decide) (c₀:=q3) (b₀:=q0) (by decide) (by decide) (by decide) (by decide)
    exact .inl (A₃.find_mate h z k c n u a (fun _ _ => rfl) d.shift (.inl rfl))
  · have d := f.pair_site z.toCriticalNet L r o (by decide) v (i:=2)
      (by unfold shield Two;decide) (c₀:=q2) (b₀:=q1) (by decide) (by decide) (by decide) (by decide)
    exact .inr (A₃.find_mate h z k c (n+1) u D e
      (d.shift.rename backName ((H.sealed s).rename _)) (.inl rfl))
  have d := f.pair_site z.toCriticalNet L r o (by decide) v (i:=1)
    (by unfold shield Two;decide) (c₀:=q2) (b₀:=q0) (by decide) (by decide) (by decide) (by decide)
  exact .inr (A₃.find_mate h z k c (n+1) u D e
    (d.shift.rename backName ((H.sealed s).rename _)) (.inr rfl))
end Frontier

end Xinghan.Plane
