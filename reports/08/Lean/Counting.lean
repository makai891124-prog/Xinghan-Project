import TurnLaw
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-! Cardinalities of actual observable cosets for the two branches. -/
open Fourth Sixth.Response
noncomputable section
namespace Seventh.Turn

def count (A : Op) := Nat.card (Site ⧸ LinearMap.range A.toIntLinearMap)

theorem op_det (A : Op) : LinearMap.det A.toIntLinearMap = det A := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℤ), Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero,
    Module.Basis.finTwoProd_one, Module.Basis.coe_finTwoProd_repr]
  rfl

theorem card_image (A : Op) (ha : Function.Injective A) :
    count A = (det A).natAbs := by
  let f := A.toIntLinearMap
  let e := LinearEquiv.ofInjective f ha
  rw [count,← Submodule.natAbs_det_equiv _ e,← op_det]
  rfl

theorem count_balance (T : Op) {m : ℤ} (hm : 1 < m^2) :
    T^2 = -1 ↔ Function.Surjective T ∧ Function.Injective (plus T 1) ∧
      Function.Injective (plus T m) ∧ Function.Injective (minus T m) ∧
      count (plus T m) = count (minus T m) := by
  have key (h₁ : Function.Injective (plus T m)) (h₂ : Function.Injective (minus T m)) :
      count (plus T m) = count (minus T m) ↔
        |det (plus T m)| = |det (minus T m)| := by
    rw [card_image _ h₁,card_image _ h₂,← Int.ofNat_inj,Int.natCast_natAbs,Int.natCast_natAbs]
  constructor
  · intro h
    obtain ⟨ht,hi,he⟩ := (balance_law T hm).mp h
    obtain ⟨hp,hn⟩ := both_injective h m
    exact ⟨ht,hi,hp,hn,(key hp hn).mpr he⟩
  · rintro ⟨ht,hi,hp,hn,he⟩
    exact (balance_law T hm).mpr ⟨ht,hi,(key hp hn).mp he⟩

theorem forced_count {T : Op} (h : T^2 = -1) (m : ℤ) :
    count (plus T m) = m.natAbs^2+1 ∧ count (minus T m) = m.natAbs^2+1 := by
  obtain ⟨hd,ht⟩ := square_trace h
  obtain ⟨hp,hn⟩ := both_injective h m
  rw [card_image _ hp,card_image _ hn,det_plus,det_minus,ht,hd,mul_zero,add_zero,sub_zero]
  have hc : (m^2+1).natAbs = m.natAbs^2+1 := by
    apply Int.ofNat_inj.mp
    push_cast
    rw [abs_of_nonneg (by positivity),sq_abs]
  exact ⟨hc,hc⟩

end Seventh.Turn
