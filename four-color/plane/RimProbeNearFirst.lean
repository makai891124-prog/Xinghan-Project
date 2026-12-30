import RimProbeNearLabels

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

variable [Fintype V]

theorem FullFan.nearby_except (h : FullFan R x p) (z : CriticalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (b : 0 < viewMass (holes R x) p (afterJoint q) β) (s : Fin 5) :
    ∃ j, j ≠ s ∧ (nearby (holes R x) p (afterJoint q) x β j ∨
      nearby (holes R x) p (afterJoint q) x (oppositeBits β) j) := by
  have t := h.joint_views z k
  have a : (orbitRows (holes R x) p (afterJoint q) s β).Nonempty := by
    rw [Finset.card_pos.symm,← Int.natCast_pos,t.mass]
    exact b
  obtain ⟨f,u⟩ := a
  obtain ⟨r,d,_⟩ := orbit_mem.mp u
  have e : f ∘ ringShift p s = lockB := funext d
  obtain ⟨g,c,o,l⟩ := (t.sealed s).preserve_two r e
  have n (i : Fin 5) (w : i ≠ 0) : s+i ≠ s := fun d => w (add_left_cancel (d.trans (add_zero _).symm))
  rcases (h.rotate_five s).avoid_first z (joint_shift k s) r c e o l with
    ⟨i,w,m⟩ | ⟨i,w,m⟩
  · exact ⟨_,n i w,Or.inl ⟨s,f,u,m.shift⟩⟩
  exact ⟨_,n i w,Or.inr ⟨_,_,t.step_bits u c o l,m.shift.rename _ ((t.sealed s).rename _)⟩⟩

end Frontier

end Xinghan.Plane
