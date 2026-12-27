import ThirteenFork
import TenLift

/-!
# 分支位与原来的十时刻整数环绕同时成立

只用同一条五圈上的整数抵消规律。重新回到同一张第一位图样时，
若每个 BC 自由位都复原，十时刻整数边权就在每张面上闭合，
五圈却给出十。因此只翻一个 AD 分支位绝对不够。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}

open Xinghan.Ten (Clock stamp tape Pair)

theorem Panel.some_bc_changes (P : Panel G v x l f c)
    (bad : ¬ DoubleUse G v) (rim : RimLaw (cut G v).edge x)
    (endAt : P.send (P.half σ) = P.start τ) :
    ∃ u j, tag (cut G v).edge (lanePin x l) c u = some j ∧
      (P.frame u).bc ∧ σ j ≠ τ j := by
  apply byContradiction
  intro no
  have back (u) :
      (back5 G v x f (back5 G v x f (P.start σ) l) l u = f B ↔ P.start σ u = f B) ∧
      (back5 G v x f (back5 G v x f (P.start σ) l) l u = f C ↔ P.start σ u = f C) := by
    change (P.send (P.half σ) u = f B ↔ _) ∧ (P.send (P.half σ) u = f C ↔ _)
    rw [endAt]
    by_cases bc : (P.frame u).bc
    · have eq : P.start σ u = P.start τ u := by
        cases h : tag (cut G v).edge (lanePin x l) c u with
        | none => simp [start,realize,h,BitFiber.read]
        | some j => exact (P.at_tag h σ τ).mpr (byContradiction fun k => no ⟨u,j,h,bc,k⟩)
      rw [eq]
      exact ⟨Iff.rfl,Iff.rfl⟩
    exact ⟨iff_of_false (fun h => bc (.inl ⟨τ,h⟩)) (fun h => bc (.inl ⟨σ,h⟩)),
      iff_of_false (fun h => bc (.inr ⟨τ,h⟩)) (fun h => bc (.inr ⟨σ,h⟩))⟩
  have hs := P.all_live_of_bad bad σ
  have hc := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart hc.2.1
  obtain ⟨hd,same⟩ := P.half_valid hs
  have chd := Twin.chart_of_same P.chart same
  have clock (a) (m : a ∈ l) : Clock (P.history σ a) :=
    Ten.tape_clock P.wheel hc.1 ch hs.1 hd chd hs.2 rfl back m
  let U (a) := stamp (P.history σ a)
  have pair (a b : V) (e : (cut G v).edge a b) : Pair (U a) (U b) :=
    (clock a (P.finite.2 _ _ e).1).pair (clock b (P.finite.2 _ _ e).2) (P.hist_ne hs e)
  have mark (j) : U (x j) = Ten.outer j := Ten.tape_rim P.wheel hc.1 ch hs.1 hd chd hs.2 j
  have flat := rim (fun a b => Ten.winding (U a) (U b))
    (fun a b => Ten.integer_lift.skew _ _)
    (fun a b d ab bd da => Ten.integer_lift.flat _ _ _
      ⟨(clock a (P.finite.2 _ _ ab).1).sparse,(clock b (P.finite.2 _ _ bd).1).sparse,
       (clock d (P.finite.2 _ _ da).1).sparse,pair _ _ ab,pair _ _ bd,pair _ _ da⟩)
  exact (show (10 : Int) ≠ 0 by decide) ((Ten.integer_lift.outer_ten U mark).symm.trans flat)

/-- 同一个自由位上的任意两个真实顶点属于同一组。 -/
theorem Panel.tag_group (P : Panel G v x l f c)
    (ha : tag (cut G v).edge (lanePin x l) c a = some j)
    (hb : tag (cut G v).edge (lanePin x l) c b = some j) :
    (P.frame a).ad ↔ (P.frame b).ad := by
  rw [frame_ad,frame_ad]
  have r := mem_of_tag ha
  have s₁ := mem_of_tag hb
  obtain ⟨_,_,k⟩ := j.property
  rw [k] at r s₁
  rw [← mask_along r,← mask_along s₁]

def Panel.movesBC (P : Panel G v x l f c) :=
  ∀ σ, ∃ τ u j, P.send (P.half σ) = P.start τ ∧
    tag (cut G v).edge (lanePin x l) c u = some j ∧ (P.frame u).bc ∧ σ j ≠ τ j

theorem Panel.ad_needs_second (P : Panel G v x l f c)
    (bad : ¬ DoubleUse G v) (rim : RimLaw (cut G v).edge x)
    (ha : tag (cut G v).edge (lanePin x l) c a = some j)
    (ad : (P.frame a).ad) (ten : P.returnsAt j a) (σ : Bits G v x l c) :
    ∃ τ u k, P.send (P.half σ) = P.start τ ∧ (τ j = σ j ↔ P.rSide a) ∧
      k ≠ j ∧ tag (cut G v).edge (lanePin x l) c u = some k ∧ (P.frame u).bc ∧ σ k ≠ τ k := by
  obtain ⟨τ,eq,sync⟩ := ten σ
  obtain ⟨u,k,g,bc,h⟩ := P.some_bc_changes bad rim eq
  refine ⟨τ,u,k,eq,by simpa only [ad,true_and] using sync,?_,g,bc,h⟩
  rintro rfl
  exact (P.frame_good u).mp ((P.tag_group ha g).mp ad) bc

end Xinghan.Joint
