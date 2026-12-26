import CoherentSquare
import CoherentTrap
import ReturnWalsh

/-!
# 用总量十选择真实异步更新的子集

所有量按原始边权计，一单位为五。q 是对活动坐标预留的固定非负额度。
被冻结的 BC 坐标则按各自的实际净量入账。只要二者合计小于十，
就有某个活动坐标超过额度，且真实输出也要求这一位翻向。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph Supports cut DoubleUse)
open Xinghan.Shadow (Seat Ink Chart)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Two)
open Xinghan.BitFiber
open Xinghan.Fixed (Wheel Good Stuck5 back5 lanePin laneSupport switchCube)
open Xinghan.Twin (K)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {u z : V}

variable {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i : K G v x l c}

open Xinghan.Flux (Surface)
variable {fs : List (Ten.Face V)} {a : Bits G v x l c} {L : List (K G v x l c)}
  {j : K G v x l c} {b d : Bool}

open Xinghan.ReturnOrder (Frozen set_at set_off)
open Xinghan.CoherentTrap (fire Edge)
variable {T : Bits G v x l c → Prop} {q : K G v x l c → Int}

theorem Setup.net_sum (P : Setup G v x l f c) (h : P.live σ)
    (surface : Surface (cut G v).edge x fs) : (P.bc.map (P.net fs σ)).sum = 10 :=
  P.partition_ten h surface (fun _ _ => 0)

theorem Setup.net_gap (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (lt : P.net fs σ j < P.net fs τ j) :
    P.net fs σ j + 5 ≤ P.net fs τ j := by
  have u : ∃ n : Int, P.net fs σ j = 5 * n := P.component_units hs surface j (fun _ _ => 0)
  have w : ∃ n : Int, P.net fs τ j = 5 * n := P.component_units ht surface j (fun _ _ => 0)
  omega

theorem Setup.net_partner (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (mj : j ∈ P.bc)
    (lt : P.net fs σ j < P.net fs τ j) :
    ∃ k ∈ P.bc, k ≠ j ∧ P.net fs τ k + 5 ≤ P.net fs σ k := by
  apply byContradiction
  intro no
  have nn (k) (m : k ∈ P.bc) : 0 ≤ P.net fs τ k - P.net fs σ k := by
    by_cases e : k = j
    · subst k; omega
    apply Int.sub_nonneg_of_le
    exact Int.le_of_not_gt fun h => no ⟨k,m,e,P.net_gap ht hs surface h⟩
  have pos := ReturnWalsh.sum_positive nn ⟨j,mj,by omega⟩
  rw [← ReturnWalsh.sum_diff, P.net_sum ht surface, P.net_sum hs surface] at pos
  omega

def Setup.budget (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (L : List (K G v x l c)) (a : Bits G v x l c) (q : K G v x l c → Int) : Prop :=
  (∀ i ∈ L, 0 ≤ q i) ∧ ∀ σ, Frozen L a σ → P.live σ →
    (P.bc.map fun k => if k ∈ L then q k else P.net fs σ k).sum < 10

theorem Setup.excess (P : Setup G v x l f c) (h : P.live σ)
    (surface : Surface (cut G v).edge x fs) (bound : P.budget fs L a q)
    (fr : Frozen L a σ) : ∃ i ∈ L, q i < P.net fs σ i := by
  apply byContradiction
  intro no
  let g := fun k => if k ∈ L then q k else P.net fs σ k
  have nn (k) (_ : k ∈ P.bc) : 0 ≤ g k - P.net fs σ k := by
    by_cases m : k ∈ L
    · have ge := Int.le_of_not_gt (show ¬ q k < P.net fs σ k from fun p => no ⟨k,m,p⟩)
      simp only [g,m,↓reduceIte]
      omega
    simp [g,m]
  have pos := ReturnWalsh.sum_nonneg nn
  have cap : (P.bc.map g).sum < 10 := bound.2 σ fr h
  rw [← ReturnWalsh.sum_diff, P.net_sum h surface] at pos
  omega

theorem Setup.none_frozen (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (a : Bits G v x l c) (nn : ∀ i ∈ P.bc, 0 ≤ q i) (cap : (P.bc.map q).sum < 10) :
    P.budget fs P.bc a q := by
  refine ⟨nn,fun σ _ _ => ?_⟩
  have e : P.bc.map (fun k => if k ∈ P.bc then q k else P.net fs σ k) = P.bc.map q :=
    List.map_congr_left fun _ m => ite_eq_left m
  rwa [e]

theorem Setup.freeze_square (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (mj : j ∈ P.bc) (sq : P.square fs j)
    (rest : ∀ k ∈ P.bc, k ≠ j → k ∈ L) (a : Bits G v x l c) :
    P.budget fs L a (fun _ => 0) := by
  refine ⟨fun _ _ => Int.le_refl _,fun σ _ h => ?_⟩
  let r := if j ∈ L then 0 else P.net fs σ j
  have small : r < 10 := by
    unfold r
    split
    · decide
    · exact P.square_bound h surface sq
  have e : P.bc.map (fun k => if k ∈ L then 0 else P.net fs σ k) =
      P.bc.map (fun k => if j = k then r else 0) := by
    apply List.map_congr_left
    intro k m
    by_cases eq : j = k
    · subst k; simp [r]
    · simp [eq,rest k m (Ne.symm eq)]
  rwa [e,single_sum _ P.bc_nd mj]

noncomputable def Setup.pulse (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (q : K G v x l c → Int) (σ : Bits G v x l c) (i : K G v x l c) : Bool :=
  if q i < P.net fs σ i then !(σ i) else σ i

theorem Setup.pulse_iff (P : Setup G v x l f c) :
    σ i ≠ P.pulse fs q σ i ↔ q i < P.net fs σ i := by
  unfold Setup.pulse
  split <;> simp_all

theorem Setup.pulse_out (P : Setup G v x l f c) (nn : 0 ≤ q i)
    (go : σ i ≠ P.pulse fs q σ i) : P.pulse fs q σ i = P.out σ i := by
  have diff : σ i ≠ P.out σ i := by
    intro e
    have g := P.pulse_iff.mp go
    have z := P.net_zero fs e.symm
    omega
  exact (Bool.eq_not_of_ne (Ne.symm go)).trans (Bool.eq_not_of_ne (Ne.symm diff)).symm

theorem Setup.pulse_miss (P : Setup G v x l f c) (h : P.live σ)
    (surface : Surface (cut G v).edge x fs) (bound : P.budget fs L a q)
    (fr : Frozen L a σ) : ¬ ∀ i ∈ L, P.pulse fs q σ i = σ i := by
  obtain ⟨k,m,p⟩ := P.excess h surface bound fr
  exact fun e => (P.pulse_iff.mpr p) (e _ m).symm

end Xinghan.Joint
