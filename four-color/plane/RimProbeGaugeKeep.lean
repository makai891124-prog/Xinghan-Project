import RimProbeGaugeLimits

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

lemma shield_two : ∀ l r : Hue, l ≠ r → ∃ i : Fin 5,
    ∀ j, j ≠ i → j ≠ i+1 → Two lockB l r j ∨ Two lockB l r (j+1) := by
  unfold Two
  decide

lemma FiveViews.positive (h : FiveViews E p y T)
    (a : f ∈ orbitRows T p y s β) : 0 < viewMass T p y β := by
  rw [← h.mass s,Int.natCast_pos]
  exact Finset.card_pos.mpr ⟨_,a⟩

variable [Fintype V]

theorem FullFan.keep_outer (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (t : (holes R x).card < 5760)
    (m : threeSixes R S p)
    (a : f ∈ orbitRows (holes R x) p (afterJoint q) s β)
    (g₁ : g ∈ holes R x) (b : f ∘ p = g ∘ p)
    (w : ∀ l, l ≠ i → l ≠ i+1 → f (afterJoint q l) = g (afterJoint q l)) :
    ∀ l, f (afterJoint q l) = g (afterJoint q l) := by
  have u := h.joint_views z.toCriticalNet k
  have e : g ∘ ringShift p s = lockB := funext fun j =>
    (congrFun b (s+j)).symm.trans ((orbit_mem.mp a).2.1 j)
  obtain ⟨γ,r⟩ := u.record g₁ e
  have d : β = γ := by
    apply h.short_change z k t m (u.positive a) (u.positive r) (i:=i)
    intro l f n
    exact sideHue_inj _ _ _ ((orbit_at r l).symm.trans ((w l f n).symm.trans (orbit_at a l)))
  subst γ
  exact fun l => (orbit_at a l).trans (orbit_at r l).symm
end Frontier

end Xinghan.Plane
