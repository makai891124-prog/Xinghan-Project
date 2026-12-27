import ThirteenSharp

/-!
# 总数估计

把两个方向都能走时的半数界作为假设。几何部分独立给出这条界。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube Stuck5 runRole runHit paletteAt)
open Xinghan.Twin (K)
open Xinghan.Ten (border Time Follows)


variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {M N S : List (V → Color)} {p₁ p₂ : V → Color}


def Panel.bilateral_cap (P : Panel G v x l f c) (Q : Panel G v x l f c') :=
  (0 < (Q.traffic P).length → 2*(P.traffic Q).length ≤ max P.space.length Q.space.length) ∧
  (0 < (P.traffic Q).length → 2*(Q.traffic P).length ≤ max P.space.length Q.space.length)

theorem Panel.no_else (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (same : Same (lanePin x l) c c') (diff : mask c ≠ mask c')
    (cover : ∀ d, P.legal d → mask d = mask c ∨ mask d = mask c') :
    P.early.length + (P.traffic Q).length = P.space.length ∧
    Q.early.length + (Q.traffic P).length = Q.space.length := by
  have h := P.full_two Q same cover
  have p := P.split_rows Q
  have q := Q.split_rows P
  have a := P.flow_bound Q same diff h
  have b := Q.flow_bound P (fun _ m => (same _ m).symm) (Ne.symm diff) (P.full_rebase Q same h)
  rw [List.length_append] at a b
  omega

theorem Panel.next_power (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (h : 2*Q.space.length < P.space.length) : 4*Q.space.length ≤ P.space.length := by
  unfold space at *
  rw [block_length,block_length] at h ⊢
  rw [Nat.mul_comm,← Nat.pow_succ] at h
  have k : (ids (laneSupport x l) (cut G v).edge c').length + 1 <
      (ids (laneSupport x l) (cut G v).edge c).length := by
    apply byContradiction
    exact fun n => (Nat.not_lt.mpr (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt n))) h
  rw [Nat.mul_comm,show 4 = 2^2 by rfl,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) k

/-- 最紧比例只可能出现在二比一。更大的比至少四比一。 -/
theorem Panel.ratio_floor (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (both : P.bilateral_cap Q) (same : Same (lanePin x l) c c')
    (diff : mask c ≠ mask c') (cover : ∀ d, P.legal d → mask d = mask c ∨ mask d = mask c') :
    P.space.length + Q.space.length ≤ 3*(P.early.length + Q.early.length) ∧
    (P.space.length = Q.space.length → (P.traffic Q).length + (Q.traffic P).length ≤ P.space.length) ∧
    (P.space.length ≠ 2*Q.space.length → Q.space.length ≠ 2*P.space.length →
      P.space.length + Q.space.length ≤ 2*(P.early.length + Q.early.length)) ∧
    (4*Q.space.length ≤ P.space.length ∨ 4*P.space.length ≤ Q.space.length →
      3*(P.space.length + Q.space.length) ≤ 5*(P.early.length + Q.early.length)) := by
  obtain ⟨s,t⟩ := P.no_else Q same diff cover
  have bp := P.traffic_cap Q
  have bq := Q.traffic_cap P
  have e : P.space.length = Q.space.length →
      (P.traffic Q).length + (Q.traffic P).length ≤ P.space.length := by
    intro eq
    obtain ⟨h,k⟩ := both
    omega
  have g := P.power_gap Q
  have h := Q.power_gap P
  have i := P.next_power Q
  have j := Q.next_power P
  omega

theorem Panel.ratio_tight (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (both : P.bilateral_cap Q) (same : Same (lanePin x l) c c')
    (diff : mask c ≠ mask c') (cover : ∀ d, P.legal d → mask d = mask c ∨ mask d = mask c')
    (tight : 3*(P.early.length + Q.early.length) = P.space.length + Q.space.length) :
    (P.space.length = 2*Q.space.length ∧ P.early.length = Q.space.length ∧
      Q.early.length = 0 ∧ (P.traffic Q).length = Q.space.length ∧
      (Q.traffic P).length = Q.space.length) ∨
    (Q.space.length = 2*P.space.length ∧ Q.early.length = P.space.length ∧
      P.early.length = 0 ∧ (Q.traffic P).length = P.space.length ∧
      (P.traffic Q).length = P.space.length) := by
  obtain ⟨s,t⟩ := P.no_else Q same diff cover
  have a := P.traffic_cap Q
  have b := Q.traffic_cap P
  have r := (P.ratio_floor Q both same diff cover).2.2.1
  have pos := P.space_pos
  omega

end Xinghan.Joint
