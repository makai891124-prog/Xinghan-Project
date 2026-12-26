import TwinEndpoint
import ThinSpectrum

/-!
# 最小覆盖、三种投影与实际五步所见的出口频谱

五次联合测试全部失败的起点为覆盖集；存在第一次通过的起点为出口。
这里检验的是起点的布尔函数，频率指标是起点第一位分组的自由分量。
-/

namespace Xinghan.Twin

open Xinghan.Reduction (Graph Supports cut DoubleUse)
open Xinghan.Shadow (Seat Ink Chart)
open Xinghan.Shadow.Seat Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Link Two switchAt)
open Xinghan.BitFiber
open Xinghan.Fixed (Wheel Good Stuck5 back5 lanePin laneSupport)
open Classical

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c d y : V → Color} {u : V}

open Xinghan.SignCube (response)
open Xinghan.Clauses (Avoids Irredundant)
variable {m n : V → Bool} {r₀ : Reading}

abbrev K (G : Graph V) (v : V) (x : Seat → V) (l : List V) (c : V → Color) :=
  Key (cut G v).edge (lanePin x l) c

def Mobile (G : Graph V) (v : V) (x : Seat → V) (l : List V) (c : V → Color) :=
  ∃ d, Actual (cut G v).edge (lanePin x l) c d ∧ mask c ≠ mask d

theorem mobile_of_bit (hc : Good G v c) (other : r₀ ≠ .fst)
    (active : 0 < freeCount (laneSupport x l) (cut G v).edge c r₀) :
    Mobile G v x l c := by
  obtain ⟨rs,rep⟩ := representatives (laneSupport x l) (cut G v).edge c
  obtain ⟨full,nd,_⟩ := decompose (laneSupport x l) rep
  have mc := (full c).mpr ⟨hc,fun _ _ => rfl⟩
  obtain ⟨d,step,eq⟩ := move_of_positive (laneSupport x l) full nd mc active
  obtain ⟨a,_,one⟩ := step.unique_projection
  exact ⟨d,step,fun m => other ((one _ eq).trans (one .fst m).symm)⟩

theorem mobile_clear (w : Wheel G v x) (hs : Supports (cut G v) l)
    (ch : Chart (c ∘ x) p f) (pair : (f B).1 = (f C).1)
    (two : BitFiber.TwoMasks (cut G v).edge (lanePin x l) c m n) (go : Mobile G v x l c) :
    ¬ Stuck5 G v x f c := by
  obtain ⟨_,step,diff⟩ := go
  exact endpoint_clear w hs ch pair two step diff

theorem mobile_bound (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (pair : (f B).1 = (f C).1)
    (two : BitFiber.TwoMasks (cut G v).edge (lanePin x l) c m n) :
    Sieve.count (RimCell G v x l c) (Mobile G v x l) ≤
      Sieve.count (RimCell G v x l c) (fun y => ¬ Stuck5 G v x f y) := by
  have nd := block_nd (laneSupport x l) (cut G v).edge c
  have un : (Sieve.restrictTo (RimCell G v x l c) (Mobile G v x l)).Nodup := nd.filter _
  apply un.length_le_of_subset
  intro y h
  obtain ⟨mem,go⟩ := Clauses.mem_restrict.mp h
  obtain ⟨_,sy,_⟩ := (mem_block (laneSupport x l) hc).mp mem
  have ty : BitFiber.TwoMasks (cut G v).edge (lanePin x l) y m n :=
    fun a ha sa => two _ ha (fun j h => (sa j h).trans (sy j h))
  exact Clauses.mem_restrict.mpr ⟨mem,mobile_clear w hs (chart_of_same ch sy) pair ty go⟩

theorem constant_count (hs : Supports (cut G v) l) (x : Seat → V) (f : Ink → Color)
    (c : V → Color) :
    response (ids (laneSupport x l) (cut G v).edge c) (fun _ => false) (traceTests G v x l f c) =
      (Sieve.count (RimCell G v x l c) (fun y => ¬ Stuck5 G v x f y) : Int) := by
  rw [SignCube.response_count (ids_nd _ _ _) (ids_all _ _ _),RimCell,block,count_map]
  exact congrArg Int.ofNat (Sieve.count_congr fun σ _ => avoids_trace hs σ)

/-- 抽出保留整个命中函数的不可删减表。它与原表有完全相同的系数。
非空方向的结论另需有一份五次受阻的选择，否则出口函数恒为一。 -/
theorem minimal_signal (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (pair : (f B).1 = (f C).1)
    (two : BitFiber.TwoMasks (cut G v).edge (lanePin x l) c m n)
    (other : r₀ ≠ .fst) (active : 0 < freeCount (laneSupport x l) (cut G v).edge c r₀) :
    let L := ids (laneSupport x l) (cut G v).edge c
    let T := traceTests G v x l f c
    (∃ i, FirstExit G v x f c i) ∧ DoubleUse G v ∧
    ∃ M, M.Sublist T ∧ M.Nodup ∧ Irredundant M ∧
      (∀ σ, Avoids M σ ↔ Avoids T σ) ∧ (∀ t, response L t M = response L t T) ∧
      0 < response L (fun _ => false) M ∧
      ((∃ t, (∃ i ∈ L, t i = true) ∧ response L t M ≠ 0) ↔ M ≠ []) := by
  obtain ⟨d,step,diff⟩ := mobile_of_bit hc other active
  obtain ⟨first,win⟩ := endpoint_wins w hs ch pair two step diff
  have free := endpoint_clear w hs ch pair two step diff
  have nd := ids_nd (laneSupport x l) (cut G v).edge c
  have all := ids_all (laneSupport x l) (cut G v).edge c
  obtain ⟨M,sub,nodup,ir,eq,spec⟩ := SignCube.thin_spectrum nd all (traceTests G v x l f c)
  have h : Cell (cut G v).edge (lanePin x l) c c := ⟨hc,fun _ _ => rfl,rfl⟩
  obtain ⟨σ,e,_⟩ := (code_iff hc).mp h
  have ex : Clauses.Exit M := ⟨σ,(eq σ).mpr ((avoids_trace hs σ).mpr (by rwa [e]))⟩
  refine ⟨first,win,M,sub,nodup,ir,eq,spec,
    (SignCube.response_positive nd all _).mpr ex,?_⟩
  rw [SignCube.response_irredundant nd all ir]
  exact ⟨And.right,fun h => ⟨ex,h⟩⟩

theorem zero_rigid (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (pair : (f B).1 = (f C).1)
    (two : BitFiber.TwoMasks (cut G v).edge (lanePin x l) c m n)
    {L : List (K G v x l c)} (nd : L.Nodup) (all : ∀ i, i ∈ L)
    (zero : ∀ t, response L t (traceTests G v x l f c) = 0) :
    (∀ y ∈ RimCell G v x l c, ∀ a : Reading, a ≠ .fst →
        freeCount (laneSupport x l) (cut G v).edge y a = 0) ∧
    ∃ M, M.Sublist (traceTests G v x l f c) ∧ M.Nodup ∧ ¬ Clauses.Exit M ∧
      Irredundant M ∧ Sieve.count L (fun i => Clauses.Used i M) < M.length := by
  have no := (SignCube.response_zero_iff nd all _).mp zero
  refine ⟨?_,Clauses.tarsi_core nd no⟩
  intro y mem a other
  have cell := (mem_block (laneSupport x l) hc).mp mem
  obtain ⟨σ,e,_⟩ := (code_iff hc).mp cell
  have ty : BitFiber.TwoMasks (cut G v).edge (lanePin x l) y m n :=
    fun z hz sz => two _ hz (fun j h => (sz j h).trans (cell.2.1 j h))
  apply byContradiction
  intro ne
  have go := mobile_of_bit cell.1 other (Nat.pos_of_ne_zero ne)
  have exit := mobile_clear w hs (chart_of_same ch cell.2.1) pair ty go
  exact no ⟨σ,(avoids_trace hs σ).mpr (by rwa [e])⟩

end Xinghan.Twin
