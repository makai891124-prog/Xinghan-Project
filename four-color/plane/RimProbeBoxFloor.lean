import RimProbeBoxSend

noncomputable section
open FourColor FourColor.Hypermap Function
namespace Xinghan.Plane

namespace Frontier

open Classical Spin
variable {V I K : Type} [CommRing K]
variable {E : Finset (V × V)} {p : I → Fin 5 → V}
variable {b : Hue ≃ K}

variable [IsDomain K] [Fintype V] [Fintype I]
variable {m : Patched V I → ℕ}

theorem bandGraph.mute (b : Hue ≃ K) (t : gateApart p)
    (E : Finset (V × V)) (i : I) (h : ∀ v, insideDots m i v = 0) :
    fieldMoment (bandGraph E p) (legalPanel (bandGraph E p)) m b = 0 := by
  rw [bandGraph.total b t]
  apply Finset.sum_eq_zero
  intro f _
  apply mul_eq_zero_of_right
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have r : insideDots m i = centerDots 0 := by
    funext v
    rw [h]
    cases v <;> rfl
  rw [r,localTrace.score,bandScore.zero]

theorem bandGraph.units (t : gateApart p)
    (k : tipCount (bandGraph E p).toList m % 2 = 1) (i : I) :
    1 ≤ (∑ v, insideDots m i v) := by
  have h := (fieldMoment.parity _ _ TwoBits.naming).mpr k
  by_contra! d
  apply h
  apply bandGraph.mute _ t E i
  intro v
  have w : insideDots m i v ≤ (∑ x, insideDots m i x) :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  omega

theorem bandGraph.floor (t : gateApart p)
    (k : tipCount (bandGraph E p).toList m % 2 = 1) :
    Fintype.card I + (∑ v, outsideDots m v) ≤ ∑ v, m v := by
  have e : Fintype.card I ≤ ∑ i, ∑ v, insideDots m i v := by
    simpa using (Finset.sum_le_sum (s:=Finset.univ)
      fun i _ => bandGraph.units t k i)
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,add_comm (Fintype.card I)]
  exact Nat.add_le_add_left e _
end Frontier

end Xinghan.Plane
