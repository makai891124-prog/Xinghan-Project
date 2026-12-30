import RimProbeMarkStep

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

lemma FullFan.as_cap (z : CriticalNet R S) (h : FullFan R x p) :
    FiveCap (omitAt R x) R S x p :=
  ⟨z.simple,z.drawn,z.names,h.omission z.simple,h.spoke,fun _ _ e => e.2.2,
   fun _ _ e => ⟨e.1,e.2.1⟩⟩

variable [Fintype V]

theorem FullFan.one_number (z : CriticalNet R S) (h : FullFan R x p) (s t : Fin 5) :
    oneMark (omitAt R x) p s = oneMark (omitAt R x) p t := by
  let F := oneMark (omitAt R x) p
  have step (i : Fin 5) : F i = F (nxt i) := by
    have k : ∀ i : Fin 5, i+2+2+2 = nxt i := by decide
    rw [← k]
    exact (h.mark_step z i).symm.trans
      ((h.mark_step z (i+2)).symm.trans (h.mark_step z (i+2+2)).symm)
  have all (i : Fin 5) : F s = F i → F s = F (nxt i) := fun q => q.trans (step i)
  rcases around_five s t with rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact step _
  · exact all _ (step _)
  · exact all _ (all _ (step _))
  exact all _ (all _ (all _ (step _)))

lemma lone_weight (h : FiveBand L p) (s : Fin 5) :
    loneTrace L p s ↔ 0 < oneMark L p s := by
  apply trace_to_count h s
  intro i
  have r : ∀ j, spot (pentCode (false,true)) j ↔ j = 0 := by unfold spot; decide
  rw [r]
  exact ⟨fun q => q.symm ▸ add_zero s,fun q => add_left_cancel (q.trans (add_zero s).symm)⟩

theorem FullFan.first_positive (z : CriticalNet R S) (h : FullFan R x p) :
    0 < oneMark (omitAt R x) p 0 := by
  let L := omitAt R x
  have w := h.omission z.simple
  have b (s : Fin 5) (q : loneTrace L p s) : 0 < oneMark L p 0 :=
    (h.one_number z s 0) ▸ ((lone_weight w s).mp q)
  rcases pivot_rows w ((h.as_cap z).pivot z) 0 with a|a|a|a
  · have d : twinTrace L p 0 ↔ 0 < pentCount L (ringShift p 0) (false,false) := by
      apply trace_to_count w 0
      intro i
      rw [zero_add]
      unfold twoSpots
      exact (show ∀ j, spot (pentCode (false,false)) j ↔ j = 0 ∨ j = nxt 0
        by unfold spot;decide) i
    have k := d.mp a
    exact (ne_of_gt k (no_missing_mark z (h.rotate_five 0) false)).elim
  · exact b _ a
  · exact b _ a
  exact b _ a

end Frontier

end Xinghan.Plane
