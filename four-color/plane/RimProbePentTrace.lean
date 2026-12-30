import RimProbePentGrid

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

lemma code_rotate (s : Fin 5) (g : V → Hue) (p : Fin 5 → V) (i : Fin 5) :
    spot (g ∘ ringShift p s) i ↔ spot (g ∘ p) (s+i) := by
  simp only [spot,comp_apply,ringShift,nxt,add_assoc]

variable [Fintype V]

lemma pentCount.pos {e : Bool × Bool} : 0 < pentCount L p e ↔
    ∃ f : V → Hue, Kempe.Proper L f ∧ f ∘ p = pentCode e := by
  unfold pentCount weightAt
  rw [Int.natCast_pos,Finset.card_pos]
  simp only [Finset.Nonempty,Finset.mem_filter,rim_rows]

theorem trace_to_count (h : FiveBand L p) (s : Fin 5) (e : Bool × Bool)
    (d : ∀ i, spot (pentCode e) i ↔ D (s+i)) :
    traceAt L p D ↔ 0 < pentCount L (ringShift p s) e := by
  rw [pentCount.pos]
  constructor
  · rintro ⟨f,m,k⟩
    have w : agreeOn Finset.univ (pentCode e) (f ∘ ringShift p s) :=
      fun i _ j _ => spots_complete (pentCode.good e) ((h.rotate s).good m)
        (fun i => (d i).trans (((code_rotate s f p i).trans (k _)).symm)) i j
    obtain ⟨b,r,g⟩ := w.align
    exact ⟨b ∘ f,fun _ _ t => r.ne (m t),funext fun i => g i (Finset.mem_univ _)⟩
  rintro ⟨f,m,k⟩
  refine ⟨f,m,fun i => ?_⟩
  obtain ⟨j,rfl⟩ : ∃ j, s+j = i := ⟨i-s,by abel⟩
  rw [← code_rotate s f p j,k]
  exact d j

end Frontier

end Xinghan.Plane
