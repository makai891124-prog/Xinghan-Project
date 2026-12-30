import RimProbeForkDegree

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
variable {a₁ b₁ c₁ d₁ : V}

/-- This is a proposed strengthening. Only its use as a hypothesis is proved here. -/
def ArcExtension (k : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (L : V → V → Prop) (K : Finset V) (v a b c d : V),
    Neighbours L → Drawn L → CoversNames L K → robustFive L K →
    k ≤ (friends L K v).card → FourArc L v a b c d →
    (∃ f : V → Hue, Kempe.Proper L f) → alternating L a b c d

variable [Fintype V]

theorem MaximalNet.forbid_arc (z : MaximalNet R S) (h : FullFan R x p)
    (d : clearFlanks R S p) {k : ℕ} (n : k ≤ (friends R S (p 0)).card + 1) :
    ¬ArcExtension k := by
  intro g
  have f := z.toCriticalNet
  have e := h.spoke 0
  have t := g _ _ _ _ _ _ _ (quotient_undirected z.simple _) (collapse_edge z.drawn e
    (z.simple.diff _ _ e)) (contraction_names f e) (h.clear z d)
    (n.trans (h.raised f)) (h.arc f) (contraction_paint f e)
  exact z.failure (fork_restore z.simple h t)

theorem MaximalNet.isolated_forbids_eight (z : MaximalNet R S) (a : x ∈ degreeFive R S)
    (d : ¬besideFive R S x) : ¬ArcExtension 8 := by
  obtain ⟨v,b,c⟩ := z.five_exception a
  have n := away_low z.toCriticalNet d b
  obtain ⟨i,k⟩ := Finset.mem_filter.mp a
  obtain ⟨p,h⟩ := z.fan i k
  obtain ⟨s,rfl⟩ := h.full v b
  have q := h.rotate_five s
  have r (j) : ringShift p s j ∉ degreeFive R S :=
    fun t => d ⟨_,t,q.spoke j⟩
  apply z.forbid_arc q ⟨r _,r _⟩
  rw [ringShift,add_zero]
  omega

def HasTriple (R : V → V → Prop) (S : Finset V) (x : V) :=
  ∃ p : Fin 5 → V, FullFan R x p ∧ clearFlanks R S p ∧ p 0 ∉ degreeFive R S

theorem MaximalNet.triple_forbids_seven (z : MaximalNet R S) (a : HasTriple R S x) :
    ¬ArcExtension 7 := by
  obtain ⟨p,h,d,q⟩ := a
  apply z.forbid_arc h d
  have m := (z.names _ _ (h.spoke 0)).2
  have n := at_least_five z.toCriticalNet m
  have b : (friends R S (p 0)).card ≠ 5 := fun t => q (Finset.mem_filter.mpr ⟨m,t⟩)
  omega

end Frontier

end Xinghan.Plane
