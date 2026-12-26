import ElevenSmallSide
import ElevenMate

/-! 在任意固定的 AD 方向下，短表的一切非零实现共用同一 BC 初始方向。 -/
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

theorem Setup.frozen_ad (P : Setup G v x l f c)
    (fix : Frozen P.bc ρ σ) (fix' : Frozen P.bc ρ τ) (ad : mask c d ≠ (f B).1) :
    P.start σ d = P.start τ d := by
  cases mark : tag (cut G v).edge (lanePin x l) c d with
  | none => exact P.locked mark
  | some j =>
    have n : j ∉ P.bc := fun m => ad (P.bc_member m ((tag_mem_iff j d).mp mark))
    exact (P.bit_eq mark).mpr ((fix j n).trans (fix' j n).symm)

theorem Setup.eight_direction (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (small : (fs.flatMap (P.collarAt i)).length ≤ 8)
    (fix : Frozen P.bc ρ σ) (fix' : Frozen P.bc ρ τ)
    (hs : P.live σ) (hs' : P.live (toggleAt i σ))
    (ht : P.live τ) (ht' : P.live (toggleAt i τ))
    (nz : P.net fs σ i ≠ 0) (nz' : P.net fs τ i ≠ 0) :
    σ i = τ i := by
  obtain ⟨_,_,b,d,_,_,g,ev,_⟩ := P.all_eight_pair hs hs' surface links nz small
  obtain ⟨_,_,u,z,_,_,g',ev',_⟩ := P.all_eight_pair ht ht' surface links nz' small
  have go : P.out σ i ≠ σ i := fun h => nz (P.net_zero fs h)
  have bd := P.actual_gate surface g
  have uz := P.actual_gate surface g'
  have zu := P.collar_symm uz
  have h0 : P.heightSix σ i z = 0 := by
    rw [P.center_iff hs zu,P.initial_d hs,P.frozen_ad fix fix' zu.1,P.half_mask hs ht,← P.initial_d ht]
    exact (P.center_iff ht zu).mp (P.event_center ht uz ev')
  by_cases op : P.opposed fs σ i
  · have count := P.oct_center_count hs hs' surface links op nz small
    have hit := P.event_center hs bd ev
    have same := P.level_unique hs surface count g.symm hit _ _ g'.symm h0
    subst z
    exact P.center_agreement hs ht surface links go bd uz ev ev'
      (fun a => P.heightSix σ i a = 0) hit count
  obtain ⟨w,uw,diff⟩ := P.event_mates ht ht' surface links nz' small g' ev'
  have off : ¬ P.alignedAt σ u := fun on' =>
    diff (P.small_side_mate hs hs' surface nz small g' uw on')
  have key : P.darkCenter σ i z := ⟨mt (P.align_iff hs uz).mpr off,h0⟩
  have count := P.mixed_center_count hs hs' surface op nz small
  have hit := P.event_dark hs bd ev
  have same := (P.flagCount_one (P.darkCenter σ i) hs surface g.symm hit).2 count _ _ g'.symm key
  subst z
  exact P.center_agreement hs ht surface links go bd uz ev ev' _ hit count

/-- 只在假值能见证非零净量时取真。长表保留给定起点的方向。 -/
noncomputable def Setup.silence (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (ρ : Bits G v x l c) : Bits G v x l c := fun i =>
  if i ∈ P.bc ∧ (fs.flatMap (P.collarAt i)).length ≤ 8 then
    decide (∃ σ, Frozen P.bc ρ σ ∧ P.live σ ∧ P.live (toggleAt i σ) ∧
      P.net fs σ i ≠ 0 ∧ σ i = false)
  else ρ i

theorem Setup.silence_fixed (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (ρ : Bits G v x l c) :
    Frozen P.bc ρ (P.silence fs ρ) ∧
    ∀ i, 8 < (fs.flatMap (P.collarAt i)).length → P.silence fs ρ i = ρ i := by
  constructor
  · intro i h
    exact ite_eq_right (fun t => h t.1)
  · intro i h
    exact ite_eq_right (fun t => Nat.not_le.mpr h t.2)

/-- 其它长位可以任意重设。该短位的选择只依赖冻结的非 BC 位。 -/
theorem Setup.silence_zero (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (m : i ∈ P.bc) (small : (fs.flatMap (P.collarAt i)).length ≤ 8)
    (fix : Frozen P.bc ρ σ) (atBit : σ i = P.silence fs ρ i)
    (hs : P.live σ) (ht : P.live (toggleAt i σ)) : P.net fs σ i = 0 := by
  apply byContradiction
  intro nz
  unfold Setup.silence at atBit
  rw [ite_eq_left ⟨m,small⟩] at atBit
  cases e : σ i with
  | false =>
    have yes := of_decide_eq_false (atBit.symm.trans e)
    exact yes ⟨σ,fix,hs,ht,nz,e⟩
  | true =>
    obtain ⟨τ,f',t,t',n,g⟩ := of_decide_eq_true (atBit.symm.trans e)
    have h := P.eight_direction surface links small fix f' hs ht t t' nz n
    exact Bool.noConfusion (e.symm.trans (h.trans g))

theorem Setup.eight_exit (P : Setup G v x l f c) (ρ : Bits G v x l c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (short : ∀ i ∈ P.bc, (fs.flatMap (P.collarAt i)).length ≤ 8) :
    P.exitAt (P.silence fs ρ) ∨ ∃ i ∈ P.bc, P.exitAt (toggleAt i (P.silence fs ρ)) := by
  by_cases hs : P.live (P.silence fs ρ)
  · obtain ⟨i,m,_,⟨r,h⟩,alt⟩ := P.boundary_alternative hs surface links
    refine .inr ⟨i,m,?_⟩
    rcases alt with e|⟨ht,_⟩
    · exact e
    have := P.silence_zero surface links m (short i m) (P.silence_fixed fs ρ).1 rfl hs ht
    omega
  · exact .inl (P.exit_of_dead hs)

theorem Setup.eight_double (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (short : ∀ i ∈ P.bc, (fs.flatMap (P.collarAt i)).length ≤ 8) : DoubleUse G v := by
  rcases P.eight_exit (fun _ => false) surface links short with h|⟨_,_,h⟩ <;> exact P.wins h

end Xinghan.Joint
