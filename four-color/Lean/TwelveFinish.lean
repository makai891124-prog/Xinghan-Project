import TwelveBound
import TwelveCyclic

/-! 两个相反起点必须在同一张表上付出代价。同时指定所有不足十二项的位。 -/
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


noncomputable def Setup.chooseTen (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (ρ : Bits G v x l c) : Bits G v x l c := fun i =>
  if i ∈ P.bc ∧ (fs.flatMap (P.collarAt i)).length < 12 then
    decide (∃ σ, Frozen P.bc ρ σ ∧ P.net fs σ i ≠ 0 ∧ σ i = false)
  else ρ i

theorem Setup.ten_zero (P : Setup G v x l f c) (all : ∀ ξ, P.live ξ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (m : i ∈ P.bc) (small : (fs.flatMap (P.collarAt i)).length < 12)
    (fix : Frozen P.bc ρ σ) (atBit : σ i = P.chooseTen fs ρ i) :
    P.net fs σ i = 0 := by
  apply byContradiction
  intro nz
  unfold Setup.chooseTen at atBit
  rw [ite_eq_left ⟨m,small⟩] at atBit
  cases e : σ i with
  | false => exact of_decide_eq_false (atBit.symm.trans e) ⟨σ,fix,nz,e⟩
  | true =>
    obtain ⟨τ,f',n,g⟩ := of_decide_eq_true (atBit.symm.trans e)
    exact Nat.not_le.mpr small (P.pair_twelve all surface links fix f' (by simp [e,g]) nz n)

def Setup.reducedTen (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (ρ σ : Bits G v x l c) :=
  Frozen P.bc ρ σ ∧ ∀ i ∈ P.bc, (fs.flatMap (P.collarAt i)).length < 12 →
    σ i = P.chooseTen fs ρ i

def Setup.witnessTen (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (ρ : Bits G v x l c) (i : K G v x l c) (b : Bool) :=
  ∃ σ, P.reducedTen fs ρ σ ∧ σ i = b ∧ P.oddRecord fs σ i

theorem Setup.paired_long (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (ρ : Bits G v x l c) :
    ∃ i ∈ P.bc, 12 ≤ (fs.flatMap (P.collarAt i)).length ∧ ∀ b, P.witnessTen fs ρ i b := by
  have all : ∀ τ, P.live τ := fun τ => byContradiction fun h => bad (P.wins (P.exit_of_dead h))
  let σ := fun i => if i ∈ P.bc ∧ 12 ≤ (fs.flatMap (P.collarAt i)).length
    then decide (P.witnessTen fs ρ i false) else P.chooseTen fs ρ i
  have red : P.reducedTen fs ρ σ := by
    constructor
    · intro i off
      unfold σ
      rw [ite_eq_right (fun t => off t.1)]
      exact ite_eq_right (fun t => off t.1)
    · intro i _ small
      exact ite_eq_right (fun t => by omega)
  obtain ⟨i,record⟩ := P.odd_everywhere bad surface links σ
  have long : 12 ≤ (fs.flatMap (P.collarAt i)).length := by
    apply Nat.le_of_not_lt
    intro lt
    have h := P.ten_zero all surface links record.1 lt red.1 (red.2 i record.1 lt)
    obtain ⟨r,w⟩ := record.2.2.1
    omega
  refine ⟨i,record.1,long,?_⟩
  have eq : σ i = decide (P.witnessTen fs ρ i false) := ite_eq_left ⟨record.1,long⟩
  have on : σ i = true := by
    cases k : σ i with
    | true => rfl
    | false => exact (of_decide_eq_false (eq.symm.trans k) ⟨σ,red,k,record⟩).elim
  intro b
  cases b
  · exact of_decide_eq_true (eq.symm.trans on)
  · exact ⟨σ,red,on,record⟩

theorem Setup.ten_double (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (small : ∀ i ∈ P.bc, (fs.flatMap (P.collarAt i)).length < 12) : DoubleUse G v := by
  apply byContradiction
  intro bad
  obtain ⟨i,m,h,_⟩ := P.paired_long bad surface links (fun _ => false)
  exact Nat.not_le.mpr (small i m) h

end Xinghan.Joint
