import RimProbeGaugeOuter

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

variable {M : (Fin 5 → Bool) → ℤ}

variable [Fintype V]

theorem FullFan.joint_anchor (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (t : (holes R x).card < 5760)
    (m : threeSixes R S p)
    (a : f ∈ holes R x) (n : l ≠ r₀)
    (s : Two f l r₀ (afterJoint q i)) :
    ∃ j, Link (omitAt R x) f l r₀ (afterJoint q i) (p j) := by
  by_contra! e
  have o := component_closed (omitAt R x) f l r₀ (afterJoint q i)
  have u := rim_rows.mpr (swap_proper (rim_rows.mp a) o)
  obtain ⟨j,d⟩ := h.screen z.toCriticalNet a n
  have b := h.short_outer z k t m a u (i:=j) (funext fun r => (paint_out (e r)).symm)
    (fun l c w => (paint_out (h.away z.toCriticalNet rfl k e (i:=l+1)
      (by rw [add_sub_cancel_right];exact d l c w))).symm) i
  rw [paint_in (Walk.start s)] at b
  rcases s with r|r
  · exact n (by simpa [r,Kempe.flip] using b)
  simp [r,Kempe.flip,n.symm] at b
end Frontier

end Xinghan.Plane
