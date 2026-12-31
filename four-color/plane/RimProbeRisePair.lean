import RimProbeRiseRing

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin Pairing
variable {V D : Type} [Fintype D] {R : V → V → Prop} {S : Finset V}
variable {G : Hypermap D} {k : D → V}
variable {z : S → Hue} {e a d : D}

variable {x y w : S} {σ : Hue → Hue}
variable {t l : S → Hue} {u v i j : S} {U : S → Prop}

variable {w₀ : V} {r : Fin 5 → V}

theorem FullFan.lone (h : FullFan R x.val r) (m : Neighbours R)
    (s : CoversNames R S) (l : edgeLegal (arcPorts R S) z) :
    ∃ y, soloPaint R (echoPaint z x y) x y := by
  let b : Fin 5 → S := fun i => ⟨r i,(s _ _ (h.spoke i)).2⟩
  have f : rimCycleOK (z ∘ b) :=
    fun i => (arcPorts.proper m).mp l _ _ (h.next_five i)
  obtain ⟨i,g⟩ := rimCycleOK.unique_colour f
  refine ⟨b i,echoPaint.solo m l (h.spoke i) ?_⟩
  intro j a k
  obtain ⟨w,e⟩ := h.full _ a
  have q : j = b w := Subtype.ext e.symm
  rw [q] at k
  exact q.trans (congrArg b (g w k))

theorem FullFan.single_gap (h : FullFan R x.val r) (m : Neighbours R)
    (s : CoversNames R S) (a : CanUse R Quad) :
    ∃ y z t, soloPaint R z x y ∧ soloPaint R t x y ∧
      ¬connect (forceArc R z t) x y := by
  obtain ⟨z,b⟩ := (arcPorts.palette m s).mpr a
  have l := legalPanel.mem.mp b
  obtain ⟨y,q⟩ := h.lone m s l
  let σ := Equiv.swap (z y) (z x)
  have p := q.rename σ.injective
  let t := σ ∘ echoPaint z x y
  have j : t x = z x := by simp [t,σ,echoPaint]
  refine ⟨y,_,_,q,p,?_⟩
  suffices ∀ i, connect (forceArc R (echoPaint z x y) t) x i → i = x by
    exact fun v => m.diff _ _ q.link (congrArg Subtype.val (this _ v).symm)
  intro i k
  induction k with
  | refl => rfl
  | @tail g w _ f ih =>
    subst g
    have u : w ≠ x := fun r => m.diff _ _ f.1 (congrArg Subtype.val r.symm)
    have v : t x = echoPaint z x y w := f.2
    rw [j,echoPaint,ite_eq_right u] at v
    exact False.elim ((arcPorts.proper m).mp l _ _ f.1 v)

end Frontier

end Xinghan.Plane
