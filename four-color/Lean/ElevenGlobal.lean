import ElevenProduct
import ElevenCycle

/-! 沿奇数倍双绕数逐次改变一个初始方向。每个状态重新读取整张图。 -/
namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e : V}
  {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

open Xinghan.Ten (stamp Time Clock Avoid)
variable {u z w y g h : V}

def Setup.oddRecord (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) :=
  i ∈ P.bc ∧ P.out σ i ≠ σ i ∧ (∃ r : Int, P.net fs σ i = 20 * r + 10) ∧
  (∃ n : Nat, 4 ≤ n ∧ (fs.flatMap (P.collarAt i)).length = 2 * n) ∧
  ((¬ 2 ∣ P.outerSum fs σ i ∧ 2 ∣ P.innerSum fs σ i true ∧ P.dividesRoads σ i ∧
    ((fs.flatMap (P.collarAt i)).length ≤ 8 →
      P.innerSum fs σ i true = 0 ∧ (P.net fs σ i = 10 ∨ P.net fs σ i = -10) ∧
      P.net fs (toggleAt i σ) i = 0 ∧ ∃ b d z w y u, P.Narrow fs σ i b d z w y u)) ∨
   (2 ∣ P.outerSum fs σ i ∧ ¬ 2 ∣ P.innerSum fs σ i true ∧
    10 ≤ (fs.flatMap (P.collarAt i)).length ∧ P.fiveCuts σ i ∧
    ∀ y, P.owner y = some i → P.rSide y))

theorem Setup.odd_everywhere (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (σ : Bits G v x l c) : ∃ i, P.oddRecord fs σ i := by
  have all : ∀ τ, P.live τ := fun τ => byContradiction fun h => bad (P.wins (P.exit_of_dead h))
  have hs := all σ
  obtain ⟨i,m,go,⟨r,h⟩,alt⟩ := P.boundary_alternative hs surface links
  obtain ⟨ht,big,branch⟩ := alt.resolve_left (fun x => bad (P.wins x))
  refine ⟨i,m,go,⟨r,h⟩,big,?_⟩
  rcases branch with ⟨outer,inner,roads⟩|⟨outer,inner,_⟩
  · refine .inl ⟨outer,inner,roads,fun small => ?_⟩
    have nz : P.net fs σ i ≠ 0 := by omega
    obtain ⟨zero,eq⟩ := P.only_outer_eight hs surface go small
    have := P.joint_budget hs ht surface go
    exact ⟨zero,by omega,P.eight_next_zero hs ht surface links nz small,
      P.all_eight_pinch hs ht surface links nz small⟩
  · have nz : P.innerSum fs σ i true ≠ 0 := by omega
    have := P.mixed_gap hs surface go nz
    exact .inr ⟨outer,inner,by omega,P.inner_five hs surface go nz,fun _ my =>
      P.inner_region all surface go nz my⟩

theorem Setup.cuts_double (P : Setup G v x l f c) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (safe : ∀ i ∈ P.bc, 8 ≤ (fs.flatMap (P.collarAt i)).length →
      (P.roadEscape σ i ∨ ((fs.flatMap (P.collarAt i)).length = 8 ∧
        ¬ ∃ u, P.owner u = some i ∧ P.mustPass σ u)) ∧
      ((fs.flatMap (P.collarAt i)).length ≤ 8 ∨ ¬ P.fiveCuts σ i ∨
        ∃ y, P.owner y = some i ∧ ¬ P.rSide y)) :
    DoubleUse G v := by
  apply byContradiction
  intro bad
  have all : ∀ τ, P.live τ := fun τ => byContradiction fun h => bad (P.wins (P.exit_of_dead h))
  obtain ⟨i,m,_,_,⟨n,b,h⟩,branch⟩ := P.odd_everywhere bad surface links σ
  obtain ⟨s,t⟩ := safe i m (by omega)
  rcases branch with ⟨_,_,roads,oct⟩|⟨_,_,big,five,region⟩
  · rcases s with escape|⟨eq,no⟩
    · exact P.miss_cut (all σ) (all _) escape roads
    obtain ⟨_,_,_,b,d,z,w,y,u,narrow⟩ := oct (by omega)
    exact no ⟨u,narrow.interior.2.1,narrow.cutOld⟩
  · rcases t with small|no|⟨y,my,off⟩
    · omega
    · exact no five
    · exact off (region y my)

end Xinghan.Joint
