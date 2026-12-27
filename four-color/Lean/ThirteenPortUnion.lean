import ThirteenKeptCount

/-!
# 两行入口只收一次，且每一次给出一正一负

交点沿一条门边的重复使用不重复收费，不同面上重复列出的同一个端点按重数保留。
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

noncomputable def Setup.portUnion (P : Setup G v x l f c)
    (fs : List (Face V)) (σ τ : Bits G v x l c) (i : K G v x l c) :=
  P.appearances fs i (P.eitherPort σ τ)

theorem Setup.port_inclusion (P : Setup G v x l f c)
    (fs : List (Face V)) (σ τ : Bits G v x l c) (i : K G v x l c) :
    P.portUnion fs σ τ i + P.appearances fs i (fun a => P.port σ a ∧ P.port τ a) =
      P.ports fs σ i + P.ports fs τ i := by
  unfold Setup.portUnion Setup.appearances Setup.ports
  generalize fs.flatMap (P.collarAt i) = L
  induction L with
  | nil => simp [lineSum]
  | cons e L ih =>
    obtain ⟨a,b⟩ := e
    have one : unitOf (P.eitherPort σ τ a) + unitOf (P.port σ a ∧ P.port τ a) =
        unitOf (P.port σ a) + unitOf (P.port τ a) := by
      by_cases s : P.port σ a <;> by_cases t : P.port τ a <;>
        simp [Setup.eitherPort,s,t,unitOf]
    simp only [line_cons]
    have apply_add (w x y z W X Y Z : Int) (h : w + y = W + Y) (k : x + z = X + Z) :
        w+x+(y+z) = W+X+(Y+Z) := by omega
    exact apply_add _ _ _ _ _ _ _ _ one ih

theorem Setup.clear_sum (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    tipSum (P.cleared σ τ) (fs.flatMap (P.tips i)) = -4 * P.innerSum fs σ i true := by
  rw [← P.kept_total hs ht surface go go' same same' (P.erase_ports hs ht go go' same same' diff)]
  unfold tipSum
  congr 1
  apply List.map_congr_left
  rintro ⟨y,a,b⟩ m
  obtain ⟨_,my,ya,by',ab⟩ := P.tip_spec surface m
  exact P.clear_local hs ht go go' same same' diff ab my ya by'

theorem Setup.union_budget (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    4 * (P.innerSum fs σ i true).natAbs + 2 * P.portUnion fs σ τ i ≤ P.rest fs σ τ i :=
  P.erase_budget hs ht surface go go' same same' diff (P.erase_ports hs ht go go' same same' diff)

theorem Setup.after_four (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (small : (fs.flatMap (P.collarAt i)).length < 16) (four : P.rest fs σ τ i = 4) :
    P.portUnion fs σ τ i ≤ 2 ∧
    ∀ dir, (P.keepCount fs σ τ i (P.eitherPort σ τ) dir : Int) + P.portUnion fs σ τ i = 2 := by
  have z := P.union_budget hs ht surface go go' same same' diff
  refine ⟨by omega,fun dir => ?_⟩
  have h := P.erased_each_sign hs ht surface go go' same same' diff
    (P.erase_ports hs ht go go' same same' diff) dir
  rw [(P.exact_four hs ht surface go go' same same' diff small four).2.2.1 dir] at h
  exact h

theorem Setup.six_port_only (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (small : P.rest fs σ τ i ≤ 4 * (P.innerSum fs σ i true).natAbs + 2)
    (gate : P.gateAt fs i a b) (hit : P.eitherPort σ τ a) :
    P.portUnion fs σ τ i = 1 ∧
    ∀ z w, P.gateAt fs i z w → P.eitherPort σ τ z → z = a := by
  have h := P.union_budget hs ht surface go go' same same' diff
  have k := P.flagCount_one (P.eitherPort σ τ) hs surface gate hit
  change 1 ≤ P.portUnion fs σ τ i ∧ _ at k
  have e : P.portUnion fs σ τ i = 1 := by omega
  exact ⟨e,k.2 e⟩

end Xinghan.Joint
