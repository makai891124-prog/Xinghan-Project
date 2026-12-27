import TwelveJointSize
import TwelveOuterBudget

/-! 两种初值各自承担奇数倍双绕数，需要至少十二条对边。 -/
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

open Xinghan.ReturnOrder (Frozen)
variable {ρ : Bits G v x l c}

theorem Setup.common_H (P : Setup G v x l f c) (all : ∀ ξ, P.live ξ)
    (ab : P.collar i a b) (on' : P.alignedAt σ a) (off : ¬ P.alignedAt τ a) :
    P.syncH σ a = 0 := by
  apply byContradiction
  intro ne
  have reach := P.anchor_H all ab on' ne
  have pin : tag (cut G v).edge (lanePin x l) c a = none :=
    (tag_eq (lanePin x l) reach).trans (tag_pin _ _ (.inr ⟨Seat.r,rfl⟩))
  have mem := (P.finite.2 _ _ ab.2.2.1).1
  exact off ((P.side_locked (all τ) ab.1 mem pin).mpr ((P.side_locked (all σ) ab.1 mem pin).mp on'))

theorem Setup.shared_inside (P : Setup G v x l f c) (all : ∀ ξ, P.live ξ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (τ : Bits G v x l c) :
    8 * (P.innerSum fs σ i true).natAbs +
      lineSum (fun a _ => unitOf (¬ P.sharedAD σ τ a)) (fs.flatMap (P.collarAt i)) ≤
      ((fs.flatMap (P.collarAt i)).length : Int) := by
  let φ u := if P.sharedAD σ τ u then P.insidePot σ u else 0
  let k u := unitOf (¬ P.sharedAD σ τ u)
  have point {a b} (ab : P.collar i a b) :
      let w := 4 * P.sameDet σ a b - (φ b - φ a)
      w + k a ≤ 1 ∧ -w + k a ≤ 1 := by
    have eq := P.shared_iff (all σ) (all τ) ab
    by_cases s : P.sharedAD σ τ a
    · have h := P.inside_bound (all σ) ab
      simp only [φ,k,s,eq.mp s,ite_true,unitOf,not_true_eq_false,ite_false]
      simp only [Setup.insideJump,unitOf,s.1,ite_true] at h
      omega
    have off := mt eq.mpr s
    have val : P.sameDet σ a b = 0 := by
      by_cases on' : P.alignedAt σ a
      · have n : ¬ P.alignedAt τ a := fun h => s ⟨on',h⟩
        have r := (P.align_iff (all σ) ab).mp on'
        have t := mt (P.align_iff (all τ) ab).mpr n
        simp [Setup.sameDet,Setup.syncDet,on',P.common_H all ab on' n,
          P.common_H all (P.collar_symm ab) r t]
      · exact ite_eq_right on'
    simp [val,φ,k,s,off,unitOf]
  have bound (L : List (Ten.Edge V)) (sub : L ⊆ fs.flatMap (P.collarAt i)) :
      let j := 4 * lineSum (P.sameDet σ) L - lineSum (fun a b => φ b - φ a) L
      let m := lineSum (fun a _ => k a) L
      j + m ≤ (L.length : Int) ∧ -j + m ≤ (L.length : Int) := by
    induction L with
    | nil => simp [lineSum]
    | cons e L ih =>
      obtain ⟨a,b⟩ := e
      have hit : (a,b) ∈ fs.flatMap (P.collarAt i) := sub List.mem_cons_self
      have h := point (P.mem_collar surface hit)
      have t := ih (fun _ m => sub (List.mem_cons_of_mem _ m))
      simp only [line_cons,List.length_cons] at h t ⊢
      omega
  have cost := bound _ (fun _ m => m)
  rw [P.inner_on_collar (all σ) surface go,P.collar_gradient (all σ) surface i φ] at cost
  unfold k at cost
  omega

theorem Setup.inner_pair_twelve (P : Setup G v x l f c) (all : ∀ ξ, P.live ξ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (fix : Frozen P.bc ρ σ) (fix' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    12 * (P.innerSum fs σ i true).natAbs ≤ (fs.flatMap (P.collarAt i)).length := by
  by_cases nz : P.innerSum fs σ i true = 0
  · simp [nz]
  have := P.shared_inside all surface go τ
  have := P.combined_cost (all σ) (all τ) surface go go' fix fix' diff nz
  omega

theorem Setup.pair_twelve (P : Setup G v x l f c) (all : ∀ ξ, P.live ξ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (fix : Frozen P.bc ρ σ) (fix' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.net fs σ i ≠ 0) (nz' : P.net fs τ i ≠ 0) :
    12 ≤ (fs.flatMap (P.collarAt i)).length := by
  have go : P.out σ i ≠ σ i := fun h => nz (P.net_zero fs h)
  have go' : P.out τ i ≠ τ i := fun h => nz' (P.net_zero fs h)
  have := P.inner_pair_twelve all surface go go' fix fix' diff
  have := P.inner_rigid (all σ) (all τ) surface go go' fix fix'
  have := P.integer_balance (all σ) surface go true
  have := P.integer_balance (all τ) surface go' true
  by_cases lo : (fs.flatMap (P.collarAt i)).length < 12
  · exact P.outer_pair_twelve (all σ) (all _) (all τ) surface links go go' fix fix' diff
      (by omega) (by omega)
  · omega

theorem Setup.ten_direction (P : Setup G v x l f c) (all : ∀ ξ, P.live ξ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (small : (fs.flatMap (P.collarAt i)).length ≤ 10)
    (fix : Frozen P.bc ρ σ) (fix' : Frozen P.bc ρ τ)
    (nz : P.net fs σ i ≠ 0) (nz' : P.net fs τ i ≠ 0) :
    σ i = τ i := by
  apply byContradiction
  intro diff
  have := P.pair_twelve all surface links fix fix' diff nz nz'
  omega

end Xinghan.Joint
