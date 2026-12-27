import ThirteenPortUnion
import ThirteenTwoFamilies

/-!
# 不用单翻邻居的外项合计

外项只能由两行都不同侧、且没预留给备用入口的位置出钱。
十二项的双非零极限没有一个位置可留给其他情形。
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


def Setup.doubleOff (P : Setup G v x l f c) (σ τ : Bits G v x l c) (u : V) :=
  ¬ P.alignedAt σ u ∧ ¬ P.alignedAt τ u

theorem Setup.room_le (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (ab : P.collar i a b) :
    P.room σ τ i a b ≤ unitOf (P.doubleOff σ τ a) := by
  have := unit_nonneg (P.reserve σ τ i a)
  have := unit_nonneg (P.reserve σ τ i b)
  have := unit_nonneg (P.idle σ τ i a)
  have := unit_nonneg (P.idle σ τ i b)
  unfold Setup.room
  by_cases h : P.doubleOff σ τ a
  · rw [show unitOf (P.doubleOff σ τ a) = 1 from ite_eq_left h]
    omega
  have same : P.alignedAt σ a ∨ P.alignedAt τ a := by unfold Setup.doubleOff at h; grind only
  have same' := same.imp (P.align_iff hs ab).mp (P.align_iff ht ab).mp
  rw [show unitOf (P.doubleOff σ τ a) = 0 from ite_eq_right h]
  by_cases sa : P.reserve σ τ i a
  · rw [show unitOf (P.reserve σ τ i a) = 1 from ite_eq_left sa]
    omega
  by_cases sb : P.reserve σ τ i b
  · rw [show unitOf (P.reserve σ τ i b) = 1 from ite_eq_left sb]
    omega
  by_cases d : stamp (P.history σ a) 0
  · have j : P.idle σ τ i b := ⟨(P.collar_pair hs ab).1 0 d,sb,same'⟩
    rw [show unitOf (P.idle σ τ i b) = 1 from ite_eq_left j]
    omega
  have j : P.idle σ τ i a := ⟨d,sa,same⟩
  rw [show unitOf (P.idle σ τ i a) = 1 from ite_eq_left j]
  omega

theorem Setup.two_outer_cost (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) :
    6 * (P.outerSum fs σ i).natAbs + 6 * (P.outerSum fs τ i).natAbs ≤
      P.appearances fs i (P.doubleOff σ τ) ∧
    P.appearances fs i (P.doubleOff σ τ) ≤ P.rest fs σ τ i ∧
    P.rest fs σ τ i ≤ ((fs.flatMap (P.collarAt i)).length : Int) := by
  have cover := P.room_cover hs ht surface go go' same same' diff
  have bound (L : List (Edge V)) (sub : L ⊆ fs.flatMap (P.collarAt i)) :
      lineSum (P.room σ τ i) L ≤ lineSum (fun a _ => unitOf (P.doubleOff σ τ a)) L ∧
      lineSum (fun a _ => unitOf (P.doubleOff σ τ a)) L ≤
        lineSum (fun a _ => unitOf (¬ P.sharedAD σ τ a)) L ∧
      lineSum (fun a _ => unitOf (¬ P.sharedAD σ τ a)) L ≤ (L.length : Int) := by
    induction L with
    | nil => simp [lineSum]
    | cons item L ih =>
      obtain ⟨u,z⟩ := item
      have k : (u,z) ∈ fs.flatMap (P.collarAt i) := sub List.mem_cons_self
      have au := P.room_le hs ht (P.mem_collar surface k)
      specialize ih (fun _ mem => sub (List.mem_cons_of_mem _ mem))
      have h : unitOf (P.doubleOff σ τ u) ≤ unitOf (¬ P.sharedAD σ τ u) := by
        unfold Setup.doubleOff Setup.sharedAD unitOf
        grind only
      have j := unit_bounds (¬ P.sharedAD σ τ u)
      simp only [line_cons,List.length_cons]
      omega
  have h := bound _ (fun _ k => k)
  exact ⟨Int.le_trans cover h.1,h.2⟩

theorem Setup.twelve_restricted (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (small : (fs.flatMap (P.collarAt i)).length < 16)
    (few : P.appearances fs i (P.doubleOff σ τ) < 12) :
    P.net fs σ i = 0 ∨ P.net fs τ i = 0 := by
  by_cases nz : P.net fs σ i = 0
  · exact Or.inl nz
  by_cases nt : P.net fs τ i = 0
  · exact Or.inr nt
  have go : P.out σ i ≠ σ i := fun h => nz (P.net_zero fs h)
  have go' : P.out τ i ≠ τ i := fun h => nt (P.net_zero fs h)
  have := P.inner_rigid hs ht surface go go' same same'
  have := P.integer_balance hs surface go true
  have := P.integer_balance ht surface go' true
  have := P.inner_two_rows hs ht surface go go' same same' diff
  have := (P.two_outer_cost hs ht surface go go' same same' diff).1
  omega

theorem Setup.twelve_everywhere (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.net fs σ i ≠ 0) (nt : P.net fs τ i ≠ 0)
    (small : (fs.flatMap (P.collarAt i)).length ≤ 12) :
    P.rest fs σ τ i = 12 ∧ (fs.flatMap (P.collarAt i)).length = 12 ∧
    ∀ a b, (a,b) ∈ fs.flatMap (P.collarAt i) →
      P.doubleOff σ τ a ∧ P.doubleOff σ τ b := by
  have go : P.out σ i ≠ σ i := fun h => nz (P.net_zero fs h)
  have go' : P.out τ i ≠ τ i := fun h => nt (P.net_zero fs h)
  have k := P.two_outer_cost hs ht surface go go' same same' diff
  have full : 12 ≤ P.appearances fs i (P.doubleOff σ τ) :=
    Int.le_of_not_gt fun h => nt ((P.twelve_restricted hs ht surface same same' diff
      (by omega) h).resolve_left nz)
  have hits (L : List (Edge V)) :
      lineSum (fun a _ => unitOf (P.doubleOff σ τ a)) L ≤ (L.length : Int) ∧
      ((L.length : Int) ≤ lineSum (fun a _ => unitOf (P.doubleOff σ τ a)) L →
        ∀ a b, (a,b) ∈ L → P.doubleOff σ τ a) := by
    induction L with
    | nil => simp [lineSum]
    | cons edge L ih =>
      obtain ⟨a,b⟩ := edge
      have m := unit_bounds (P.doubleOff σ τ a)
      simp only [line_cons,List.length_cons]
      refine ⟨by omega,fun enough u z mem => ?_⟩
      rcases List.mem_cons.mp mem with eq|h
      · cases eq
        apply byContradiction
        intro nope
        rw [show unitOf (P.doubleOff σ τ a) = 0 from ite_eq_right nope] at enough
        omega
      exact ih.2 (by omega) u z h
  refine ⟨by omega,by omega,fun a b h => ?_⟩
  have start := (hits _).2 (Int.le_trans (by omega : ((fs.flatMap (P.collarAt i)).length : Int) ≤ 12) full) a b h
  have ab := P.mem_collar surface h
  exact ⟨start,mt (P.align_iff hs ab).mpr start.1,mt (P.align_iff ht ab).mpr start.2⟩

end Xinghan.Joint
