import ThirteenUpperTag

/-!
# 消去入口修正之前，多少个原始合读数必须为零

以下仍只用两行和有向面表，不要求邻点沿面连通。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk Link Two)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface Integrates)
open Xinghan.Ten (stamp Time Edge)
open Xinghan.ReturnOrder (Frozen)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i j : K G v x l c} {fs : List (Ten.Face V)} {u z w y g h : V} {ρ : Bits G v x l c}


open Xinghan.Ten (Face)

theorem Setup.appearances_mono (P : Setup G v x l f c) (fs : List (Face V))
    (i : K G v x l c) {S T : V → Prop} (sub : ∀ u, S u → T u) :
    P.appearances fs i S ≤ P.appearances fs i T := by
  unfold Setup.appearances
  generalize fs.flatMap (P.collarAt i) = L
  induction L with
  | nil => simp [lineSum]
  | cons edge L ih =>
    obtain ⟨a,b⟩ := edge
    have h : unitOf (S a) ≤ unitOf (T a) := by
      have k := sub a
      unfold unitOf
      grind only
    simp only [line_cons]
    omega

noncomputable def Setup.rawSize (P : Setup G v x l f c)
    (fs : List (Face V)) (σ τ : Bits G v x l c) (i : K G v x l c) (n : Nat) :=
  P.rawCount fs σ τ i n true + P.rawCount fs σ τ i n false

theorem Setup.raw_law (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    P.rawCount fs σ τ i 0 true - P.rawCount fs σ τ i 0 false = 2 * P.innerSum fs σ i true ∧
    P.rawCount fs σ τ i 4 true - P.rawCount fs σ τ i 4 false = -2 * P.innerSum fs σ i true ∧
    P.rawCount fs σ τ i 2 true = P.rawCount fs σ τ i 2 false ∧
    P.rawSize fs σ τ i 0 + P.rawSize fs σ τ i 2 + P.rawSize fs σ τ i 4 = P.rest fs σ τ i ∧
    2 * (P.innerSum fs σ i true).natAbs + 2 * (P.outerSum fs σ i).natAbs +
      2 * (P.outerSum fs τ i).natAbs ≤ P.rawSize fs σ τ i 0 ∧
    2 * (P.outerSum fs σ i).natAbs + 2 * (P.outerSum fs τ i).natAbs ≤ P.rawSize fs σ τ i 2 ∧
    2 * (P.innerSum fs σ i true).natAbs ≤ P.rawSize fs σ τ i 4 := by
  have h := P.raw_tally hs ht surface go go' same same' diff
  have d := P.lower_bound hs ht surface go go' same same' diff
  have a := P.upper_bound hs ht surface go go' same same' diff
  have m := P.appearances_mono fs i (S := P.clearA σ τ) (T := P.faintA σ τ) (fun _ k => k.2.1)
  unfold RawSheet at h
  unfold Setup.rawSize
  omega

theorem Setup.raw_zero_net (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    (P.net fs σ i - P.net fs τ i).natAbs ≤ 5 * P.rawSize fs σ τ i 2 ∧
    (P.net fs σ i - P.net fs τ i).natAbs ≤ 5 * P.rawSize fs σ τ i 0 ∧
    (P.net fs σ i).natAbs ≤ 5 * P.rawSize fs σ τ i 0 ∧
    (P.net fs τ i).natAbs ≤ 5 * P.rawSize fs σ τ i 0 ∧
    (P.rawSize fs σ τ i 0 < 2 → P.innerSum fs σ i true = 0 ∧
      P.outerSum fs σ i = 0 ∧ P.outerSum fs τ i = 0 ∧ P.net fs σ i = 0 ∧ P.net fs τ i = 0) := by
  have := P.raw_law hs ht surface go go' same same' diff
  have := P.inner_rigid hs ht surface go go' same same'
  have := P.integer_balance hs surface go true
  have := P.integer_balance ht surface go' true
  omega

end Xinghan.Joint
