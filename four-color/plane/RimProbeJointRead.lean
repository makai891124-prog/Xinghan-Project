import RimProbeJointSides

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

variable {U : Time → V → Bool} {t : Time}

lemma one_side : ∀ l : Hue, l = q1 ∨ l = q3 → ∃ i : Fin 5,
    ∀ (j : Fin 5) (u v : Bool), j ≠ i →
      (sideHue j u = q0 ↔ sideHue j v = q0) →
      (sideHue j u = l ↔ sideHue j v = l) → u = v := by
  intro l a
  rcases a with rfl|rfl
  · exact ⟨0,by decide⟩
  exact ⟨3,by decide⟩

lemma FiveViews.side_rigid (u : FiveViews E p y T) (v : ∀ j, y j ≠ x)
    (m : closedWord T p y β) (a : f ∈ orbitRows T p y s β)
    (b : g ∈ T) (r : g ∘ ringShift p s = lockB)
    (l : fixedHue x f g q0) (d : fixedHue x f g q1 ∨ fixedHue x f g q3) :
    g ∈ orbitRows T p y s β := by
  obtain ⟨γ,k⟩ := u.record b r
  obtain ⟨e,o,h⟩ : ∃ e, (e = q1 ∨ e = q3) ∧ fixedHue x f g e :=
    d.elim (fun w => ⟨_,.inl rfl,w⟩) (fun w => ⟨_,.inr rfl,w⟩)
  obtain ⟨i,z⟩ := one_side e o
  by_cases t : β = γ
  · rwa [t]
  exfalso
  apply m (i+s)
  have n : changeBit β (i+s) = γ := by
    apply changeBit_only t
    intro j d
    have w := l _ (v j)
    have f := h _ (v j)
    rw [orbit_at a,orbit_at k] at w f
    exact z (j-s) _ _ (fun a => d (sub_eq_iff_eq_add.mp a)) w f
  rw [n,← u.mass s,Int.natCast_pos]
  exact Finset.card_pos.mpr ⟨_,k⟩

variable [Fintype V]

theorem FullFan.twin_read

    (h : FullFan R x p) (z : MaximalNet R S)
    (k : ∀ j, JointAt p R x j (q j))
    (c : closedWord (holes R x) p (afterJoint q) β)
    (d : viewMass (holes R x) p (afterJoint q) β = 8)
    (a : f ∈ orbitRows (holes R x) p (afterJoint q) s β)
    (b : g ∈ holes R x) (r : g ∘ ringShift p s = lockB)
    (l : fixedHue x f g q0) (e : fixedHue x f g q1 ∨ fixedHue x f g q3) :
    sameAway x f g := by
  have y := (h.joint_views z.toCriticalNet k).side_rigid
    (fun j => (k (j+1)).2) c a b r l e
  have t := h.twin_sides z k c d a y
  have v := e.elim id t.mpr
  have w := t.mp v
  intro i u
  exact (by decide : ∀ a b : Hue, (a = q0 ↔ b = q0) → (a = q1 ↔ b = q1) →
    (a = q3 ↔ b = q3) → a = b) _ _ (l _ u) (v _ u) (w _ u)
end Frontier

end Xinghan.Plane
