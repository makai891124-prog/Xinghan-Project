import RimProbePentCap

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier


open Classical
variable {V : Type} {R L : V → V → Prop} {x : V} {n : ℕ} {u : Fin n → V}
variable {a b c d i j k l : Fin n}

variable {K B S : Finset V} {v w y : V}

variable {U W : Finset V} {t : V}

open Spin Canopy
variable {p : Fin 5 → V} {s r m : Fin 5} {Q : V → V → Prop}
variable {f g : V → Hue}

def freePivot (L : V → V → Prop) (p : Fin 5 → V) (s : Fin 5) :=
  ∃ f : V → Hue, Kempe.Proper L f ∧ ∀ i, s ≠ i → f (p s) ≠ f (p i)

def spareColour (L : V → V → Prop) (p : Fin 5 → V) :=
  ∃ f : V → Hue, Kempe.Proper L f ∧ ∃ c, ∀ i, c ≠ f (p i)

/-- Collapsing one spoke makes its rim endpoint the only one of its colour. -/
lemma FiveCap.pivot (z : CriticalNet R S) (h : FiveCap L Q S x p) (s : Fin 5) :
    freePivot L p s := by
  let m := fuse x (p s)
  have e := h.spoke s
  have xne := h.simple.diff _ _ e
  obtain ⟨xs,v⟩ := h.names _ _ e
  have move (i : V) (b : i ∈ S) : m i ∈ S.erase x := by
    by_cases t : i = x
    · subst i
      rw [show m x = p s from fuse_here _ _]
      exact Finset.mem_erase.mpr ⟨xne.symm,v⟩
    rw [show m i = i from ite_eq_right t]
    exact Finset.mem_erase.mpr ⟨t,b⟩
  have old : CoversNames (quotientAdj Q m) (S.erase x) := by
    rintro _ _ ⟨_,i,j,g,rfl,rfl⟩
    exact ⟨move _ (h.names _ _ g).1,move _ (h.names _ _ g).2⟩
  obtain ⟨f,k⟩ := palette_iff.mp (z.smaller (Finset.erase_ssubset xs)
    (quotient_undirected h.simple _) (collapse_edge h.plan e xne) old)
  refine ⟨f,?_,fun i d => k _ _ ⟨h.rim.inj.ne d,x,p i,h.spoke i,fuse_here _ _,
    ite_eq_right (h.simple.diff _ _ (h.spoke i)).symm⟩⟩
  intro i j a
  exact k _ _ (fixed_edge h.simple (m:=m) (ite_eq_right (h.miss _ _ a).1)
    (ite_eq_right (h.miss _ _ a).2) (h.sub _ _ a))

/-- When the erased part contains a second vertex we may retain the apex. -/
lemma FiveCap.spare (z : CriticalNet R S) (h : FiveCap (outOf R U) Q S x p)
    (a : U ⊆ S \ pentSet p) (b : 2 ≤ U.card) :
    spareColour (outOf R U) p := by
  obtain ⟨v,k,t⟩ : ∃ v ∈ U, v ≠ x := by
    by_contra no
    have l : U.card ≤ 1 := Finset.card_le_one.mpr (fun i hi j hj => by
      have r : i = x := by_contra fun p => no ⟨i,hi,p⟩
      have s : j = x := by_contra fun p => no ⟨j,hj,p⟩
      exact r.trans s.symm)
    omega
  obtain ⟨r,d,s⟩ := omit_smaller h.simple h.plan h.names v
  have hv := (Finset.mem_sdiff.mp (a k)).1
  obtain ⟨f,w⟩ := palette_iff.mp (z.smaller (Finset.erase_ssubset hv) r d s)
  refine ⟨f,fun i j e => w _ _ ⟨fun r => e.2.1 (r.symm ▸ k),
    fun r => e.2.2 (r.symm ▸ k),h.sub i j e⟩,f x,fun i => ?_⟩
  exact w _ _ ⟨t.symm,fun r => (Finset.mem_sdiff.mp (a k)).2 (r ▸ in_pent p i),h.spoke i⟩

end Frontier

end Xinghan.Plane
