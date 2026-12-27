import ThirteenFourCost

/-!
# 精确计数的三个量词层次

只限四个余位时，非零内项迫使未校正的两处零项。
再限总长不足十六，内项只能为零。
若只限总长十二而不指定余位，两行双非零时必须是三组各四处。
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

theorem Setup.raw_rest_four (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (four : P.rest fs σ τ i = 4) (ne : P.innerSum fs σ i true ≠ 0) :
    (P.innerSum fs σ i true).natAbs = 1 ∧
    P.outerSum fs σ i = 0 ∧ P.outerSum fs τ i = 0 ∧
    P.rawSize fs σ τ i 0 = 2 ∧ P.rawSize fs σ τ i 2 = 0 ∧ P.rawSize fs σ τ i 4 = 2 ∧
    P.rawCount fs σ τ i 0 true = 1 + P.innerSum fs σ i true ∧
    P.rawCount fs σ τ i 0 false = 1 - P.innerSum fs σ i true ∧
    P.rawCount fs σ τ i 4 true = 1 - P.innerSum fs σ i true ∧
    P.rawCount fs σ τ i 4 false = 1 + P.innerSum fs σ i true := by
  have h := P.raw_law hs ht surface go go' same same' diff
  unfold Setup.rawSize at h ⊢
  omega

theorem Setup.raw_short_four (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (four : P.rest fs σ τ i = 4) (small : (fs.flatMap (P.collarAt i)).length < 16) :
    P.net fs σ i = 0 ∧ P.net fs τ i = 0 ∧
    P.rawCount fs σ τ i 0 true = P.rawCount fs σ τ i 0 false ∧
    P.rawCount fs σ τ i 2 true = P.rawCount fs σ τ i 2 false ∧
    P.rawCount fs σ τ i 4 true = P.rawCount fs σ τ i 4 false ∧
    P.rawCount fs σ τ i 0 true + P.rawCount fs σ τ i 2 true + P.rawCount fs σ τ i 4 true = 2 := by
  have h := P.raw_law hs ht surface go go' same same' diff
  have k := P.four_both_zero hs ht surface same same' diff go go' small (by omega)
  unfold Setup.rawSize at h
  omega

theorem Setup.raw_twelve (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.net fs σ i ≠ 0) (nt : P.net fs τ i ≠ 0)
    (small : (fs.flatMap (P.collarAt i)).length ≤ 12) :
    P.rest fs σ τ i = 12 ∧ P.innerSum fs σ i true = 0 ∧
    (P.outerSum fs σ i).natAbs = 1 ∧ (P.outerSum fs τ i).natAbs = 1 ∧
    (P.net fs σ i).natAbs = 10 ∧ (P.net fs τ i).natAbs = 10 ∧
    P.appearances fs i (P.faintA σ τ) = 2 ∧ P.appearances fs i (P.faintD σ τ) = 2 ∧
    P.appearances fs i (P.clearA σ τ) = 2 ∧
    ∀ q, P.rawCount fs σ τ i 0 q = 2 ∧ P.rawCount fs σ τ i 2 q = 2 ∧
      P.rawCount fs σ τ i 4 q = 2 := by
  have go : P.out σ i ≠ σ i := fun h => nz (P.net_zero fs h)
  have go' : P.out τ i ≠ τ i := fun h => nt (P.net_zero fs h)
  have k := P.twelve_everywhere hs ht surface same same' diff nz nt small
  have p := P.inner_two_rows hs ht surface go go' same same' diff
  have h : P.innerSum fs σ i true = 0 := by omega
  have s := P.integer_balance hs surface go true
  have t := P.integer_balance ht surface go' true
  have link := P.inner_rigid hs ht surface go go' same same'
  have r := P.raw_law hs ht surface go go' same same' diff
  have f := (P.raw_four_cost hs ht surface go go' same same' diff).2
  have law := P.raw_tally hs ht surface go go' same same' diff
  have m := P.appearances_mono fs i (S := P.clearA σ τ) (T := P.faintA σ τ) (fun _ j => j.2.1)
  have c := P.upper_bound hs ht surface go go' same same' diff
  have s0 : P.outerSum fs σ i ≠ 0 := by omega
  have t0 : P.outerSum fs τ i ≠ 0 := by omega
  have sizes : P.rawSize fs σ τ i 0 = 4 ∧ P.rawSize fs σ τ i 2 = 4 ∧
      P.rawSize fs σ τ i 4 = 4 := by omega
  unfold Setup.rawSize at sizes
  unfold RawSheet at law
  have both : ∀ q, P.rawCount fs σ τ i 0 q = 2 ∧ P.rawCount fs σ τ i 2 q = 2 ∧
      P.rawCount fs σ τ i 4 q = 2 := by intro q; cases q <;> omega
  exact ⟨k.1,h,by omega,by omega,by omega,by omega,by omega,by omega,by omega,both⟩

end Xinghan.Joint
