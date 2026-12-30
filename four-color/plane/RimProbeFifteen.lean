import RimProbeDirectMerge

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

variable {a₀ b₀ : Fin 5 → Hue} {D : Fin 5 → Prop} {T : Tables V}
variable {p₁ p₂ : Fin 5 → V}

variable [Fintype V]

lemma mark_matches {L Q : V → V → Prop} (p : Fin 5 → V) (s : Fin 5)
    (a : ∀ f, f ∘ ringShift p s = pentCode (false,true) →
        (Kempe.Proper L f ↔ Kempe.Proper Q f)) :
    oneMark L p s = oneMark Q p s := by
  unfold oneMark pentCount weightAt
  have w (f : V → Hue) :
      Kempe.Proper L f ∧ f ∘ ringShift p s = pentCode (false,true) ↔
      Kempe.Proper Q f ∧ f ∘ ringShift p s = pentCode (false,true) :=
    ⟨fun h => ⟨(a f h.2).mp h.1,h.2⟩,fun h => ⟨(a f h.2).mpr h.1,h.2⟩⟩
  congr 2
  ext f
  simp only [Finset.mem_filter,rim_rows]
  exact w f

lemma FullFan.same_marks (hr : Neighbours R) (h : FullFan R x p) (d : pivotAllowed r s) :
    oneMark (contractAt R x (p s)) p r = oneMark (omitAt R x) p r := by
  apply mark_matches
  intro f eq
  rw [h.merge_iff hr]
  exact and_iff_left (at_mark_unique eq d)

def equalMarks (R : V → V → Prop) (x : V) (p : Fin 5 → V) :=
  ∃ M : ℤ, 0 < M ∧ ∀ s r, pivotAllowed r s → oneMark (contractAt R x (p s)) p r = M

theorem FullFan.fifteen (z : CriticalNet R S) (h : FullFan R x p) :
    equalMarks R x p := by
  refine ⟨oneMark (omitAt R x) p 0,h.first_positive z,fun s r d => ?_⟩
  exact (h.same_marks z.simple d).trans (h.one_number z _ _)

def evenArc (L : V → V → Prop) (p : Fin 5 → V) :=
  ∃ M : ℤ, 0 < M ∧ oneMark L p 0 = M ∧ oneMark L p 1 = M ∧ oneMark L p 3 = M

lemma equalMarks.first (h : equalMarks R x p) : evenArc (contractAt R x (p 0)) p := by
  obtain ⟨m,a,k⟩ := h
  exact ⟨m,a,k 0 0 (by unfold pivotAllowed;decide),k 0 1 (by unfold pivotAllowed;decide),
    k 0 3 (by unfold pivotAllowed;decide)⟩

end Frontier

end Xinghan.Plane
