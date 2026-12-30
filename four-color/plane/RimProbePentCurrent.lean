import RimProbePentTrace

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

lemma pent_never_negative [Fintype V] (L : V → V → Prop) (p : Fin 5 → V)
    (e : Bool × Bool) : 0 ≤ pentCount L p e := Int.natCast_nonneg _

variable [Fintype V]

lemma pent_transfer (h : FiveBand L p) (s : Fin 5)
    (d : diskOrderOn (allEdges L) (ringShift p s)) :
    twinTrace L p (nxt s) ∨ loneTrace L p s ↔
    twinTrace L p s ∨ loneTrace L p (nxt (nxt s)) := by
  let q := ringShift p s
  have zero (i : Fin 5) : s + i = s ↔ i = 0 :=
    ⟨fun h => add_left_cancel (h.trans (add_zero s).symm),fun e => e.symm ▸ add_zero s⟩
  have a : twinTrace L p s ↔ 0 < pentCount L q (false,false) := by
    apply trace_to_count h s
    intro i
    have e : ∀ j, spot (pentCode (false,false)) j ↔ j = 0 ∨ j = 1 := by unfold spot; decide
    rw [e,twoSpots,nxt,zero,add_right_inj]
  have b : twinTrace L p (nxt s) ↔ 0 < pentCount L q (true,false) := by
    apply trace_to_count h s
    intro i
    have e : ∀ j, spot (pentCode (true,false)) j ↔ j = 1 ∨ j = 1+1 := by unfold spot; decide
    rw [e,twoSpots,nxt,nxt,add_assoc,add_right_inj,add_right_inj]
  have c : loneTrace L p s ↔ 0 < pentCount L q (false,true) := by
    apply trace_to_count h s
    intro i
    have e : ∀ j, spot (pentCode (false,true)) j ↔ j = 0 := by unfold spot; decide
    rw [e,zero]
  have g : loneTrace L p (nxt (nxt s)) ↔ 0 < pentCount L q (true,true) := by
    apply trace_to_count h s
    intro i
    have e : ∀ j, spot (pentCode (true,true)) j ↔ j = 1+1 := by unfold spot; decide
    rw [e,nxt,nxt,add_assoc,add_right_inj]
  rw [a,b,c,g]
  have v := pent_grid (h.rotate s) d
  have r := pent_never_negative L q (false,false)
  have u := pent_never_negative L q (false,true)
  have w := pent_never_negative L q (true,false)
  have t := pent_never_negative L q (true,true)
  change pentCount L q _ + pentCount L q _ = pentCount L q _ + pentCount L q _ at v
  omega

theorem FiveCap.current (h : FiveCap L Q S x p) :
    Circulates (twinTrace L p) (loneTrace L p) :=
  fun i => pent_transfer h.rim i (h.disk i)

end Frontier

end Xinghan.Plane
