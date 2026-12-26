import SharedPort
import SharedBalance

/-!
# 四个初始 BC 分量的固定配对

先固定每个分量的中间读数顶点。任取一位，单独翻转它读取的中间
自由分量，就能找出一位对所有实现都与它互补。另两位由总量十互补。
任一对的读数若落在两个独立的自由分量，可只翻一端，与恒和五矛盾。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {fs : List (Ten.Face V)}
  {i j : K G v x l c} {a b : V}

theorem Setup.pair_tag (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (ri : P.reads fs i a) (rj : P.reads fs j b)
    (sum : ∀ s, P.net fs s i + P.net fs s j = 5) (σ : Bits G v x l c) :
    tag (cut G v).edge (lanePin x l) (P.half σ) a =
      tag (cut G v).edge (lanePin x l) (P.half σ) b := by
  obtain ⟨k,ma⟩ := ri.2.1 σ
  obtain ⟨τ,flip⟩ := P.middle_flip bad σ k
  have change := mt (ri.2.2 σ τ).mp ((flip a).mpr ma)
  rw [ma]
  apply Eq.symm
  apply (flip b).mp
  intro same
  have eq := (rj.2.2 σ τ).mpr same
  have v₀ := sum σ
  have v₁ := sum τ
  omega

theorem Setup.paired_reader (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (surface : Surface (cut G v).edge x fs) (tight : P.tight fs)
    (z : K G v x l c → V) (readers : ∀ r ∈ P.bc, P.reads fs r (z r))
    (mi : i ∈ P.bc) (σ : Bits G v x l c) :
    ∃ j ∈ P.bc, j ≠ i ∧ ∀ s, P.net fs s i + P.net fs s j = 5 := by
  obtain ⟨k,mark⟩ := (readers i mi).2.1 σ
  obtain ⟨j,mj,diff,_,sum⟩ := P.middle_complement bad surface z
    (fun r mr s t => ((readers r mr).2.2 s t).mpr)
    (fun r mr s t => mt ((readers r mr).2.2 s t).mp)
    (fun r mr s => (tight.2.2 s r mr).2.1.symm)
    (fun t => P.half_mask (tight.1 t) (tight.1 σ)) mi mark
  exact ⟨j,mj,diff,sum⟩

theorem Setup.fixed_pairs (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (surface : Surface (cut G v).edge x fs) (tight : P.tight fs)
    (four : P.bc.length = 4) (σ : Bits G v x l c) :
    ∃ i j k m, P.bc.Perm [i,j,k,m] ∧
      (∀ s, P.net fs s i + P.net fs s j = 5) ∧
      (∀ s, P.net fs s k + P.net fs s m = 5) ∧
      ∃ z : K G v x l c → V, (∀ r ∈ P.bc, P.reads fs r (z r)) ∧
        tag (cut G v).edge (lanePin x l) (P.half σ) (z i) =
          tag (cut G v).edge (lanePin x l) (P.half σ) (z j) ∧
        tag (cut G v).edge (lanePin x l) (P.half σ) (z k) =
          tag (cut G v).edge (lanePin x l) (P.half σ) (z m) := by
  obtain ⟨z,readers⟩ := P.read_all bad surface tight
  obtain ⟨i,mi⟩ : ∃ i, i ∈ P.bc := by
    cases e : P.bc with
    | nil => simp [e] at four
    | cons i _ => exact ⟨i,List.mem_cons_self⟩
  obtain ⟨j,mj,diff,ij⟩ := P.paired_reader bad surface tight z readers mi σ
  let rest := (P.bc.erase i).erase j
  have mem : j ∈ P.bc.erase i := (List.mem_erase_of_ne diff).mpr mj
  have perm : P.bc.Perm (i :: j :: rest) :=
    (List.perm_cons_erase mi).trans ((List.perm_cons_erase mem).cons i)
  have two : rest.length = 2 := by
    have eq := perm.length_eq
    simp only [List.length_cons] at eq
    omega
  obtain ⟨k,m,er⟩ : ∃ k m, rest = [k,m] := by
    clear perm
    rcases rest with _|⟨k,_|⟨m,_|t⟩⟩ <;> simp_all
  rw [er] at perm
  have mk : k ∈ P.bc := perm.mem_iff.mpr (by simp)
  have mm : m ∈ P.bc := perm.mem_iff.mpr (by simp)
  have km (s) : P.net fs s k + P.net fs s m = 5 := by
    have eq := (Ten.perm_sum (perm.map (P.net fs s))).symm.trans (P.net_sum (tight.1 s) surface)
    have pair := ij s
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at eq
    omega
  exact ⟨i,j,k,m,perm,ij,km,z,readers,
    P.pair_tag bad (readers i mi) (readers j mj) ij σ,
    P.pair_tag bad (readers k mk) (readers m mm) km σ⟩

end Xinghan.Joint
