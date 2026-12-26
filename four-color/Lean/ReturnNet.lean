import ReturnMap
import ReturnFront
import ReturnOrder

/-!
# 把带符号影响的每一条边接回十步中的实际顶点

各边可使用不同的输入对，但都在同一个冻结切片内。两份初始实色的差异集
恰好是源分量，目标分量的每个顶点都能沿两轮的单侧分量差追溯到源分量。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin)
open Xinghan.Twin (K)
open Xinghan.ReturnOrder (Frozen Influence NoNegative Ranked)

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {u : V}
  {P : Setup G v x l f c} {a σ τ : Bits G v x l c}
  {L : List (K G v x l c)} {i j : K G v x l c} {b d : Bool}

theorem tag_mem_iff (i : K G v x l c) (u : V) :
    tag (cut G v).edge (lanePin x l) c u = some i ↔ i.val u := by
  refine ⟨?_,tag_of_mem i⟩
  intro eq
  unfold tag at eq
  split at eq
  · have h := Option.some.inj eq
    rw [← h]
    exact here _ _ _
  · contradiction

theorem Setup.single_source (P : Setup G v x l f c)
    (off : ∀ k, k ≠ i → σ k = τ k) (ne : σ i ≠ τ i) (u : V) :
    P.start σ u ≠ P.start τ u ↔ i.val u := by
  constructor
  · intro diff
    cases e : tag (cut G v).edge (lanePin x l) c u with
    | none => simp [Setup.start,realize,e,BitFiber.read] at diff
    | some k =>
      by_cases eq : k = i
      · subst k
        exact (tag_mem_iff i u).mp e
      · exact (diff ((P.bit_eq e).mpr (off _ eq))).elim
  · intro mem
    exact fun eq => ne ((P.bit_eq (tag_of_mem i mem)).mp eq)

/-- 一个输入对同时见证源分量全部点的改变和目标分量全部点的来源。 -/
def Setup.Wire (P : Setup G v x l f c) (L : List (K G v x l c))
    (a : Bits G v x l c) (i : K G v x l c) (b : Bool) (j : K G v x l c) (d : Bool) :=
  i ∈ L ∧ j ∈ L ∧ i ∈ P.bc ∧ j ∈ P.bc ∧
    ∃ σ τ, Frozen L a σ ∧ Frozen L a τ ∧ P.live σ ∧ P.live τ ∧
      (∀ k, k ≠ i → σ k = τ k) ∧ σ i = b ∧ σ i ≠ τ i ∧
      P.out σ j = d ∧ P.out σ j ≠ P.out τ j ∧
      (∀ z, P.start σ z ≠ P.start τ z ↔ i.val z) ∧
      ∀ u, j.val u → P.last σ u ≠ P.last τ u ∧
        ∃ z, i.val z ∧ ReturnFront.Relay G v x l f (P.start σ) (P.start τ) z u

theorem Setup.wire_iff (P : Setup G v x l f c) (sub : L ⊆ P.bc)
    (h : ∀ σ, Frozen L a σ → P.live σ) :
    P.Wire L a i b j d ↔ Influence L P.out a i b j d := by
  constructor
  · rintro ⟨mi,mj,_,_,r,t,hr,ht,_,_,off,eq,diff,out,fin,_⟩
    exact ⟨mi,mj,r,t,hr,ht,off,eq,diff,out,fin⟩
  · rintro ⟨mi,mj,r,t,hr,ht,off,eq,diff,out,fin⟩
    have cr := h r hr
    have ct := h t ht
    have src := P.single_source off diff
    refine ⟨mi,mj,sub mi,sub mj,r,t,hr,ht,cr,ct,off,eq,diff,out,fin,src,?_⟩
    intro u mem
    have change : P.last r u ≠ P.last t u := by
      rw [← P.out_exact cr,← P.out_exact ct]
      exact fun same => fin ((P.bit_eq (tag_of_mem j mem)).mp same)
    obtain ⟨z,old,relay⟩ := ReturnFront.ten_source change
    exact ⟨change,z,(src z).mp old,relay⟩

/-- 不要求相邻影响边共用一对输入。可自环，也允许中间位重复出现。 -/
inductive Setup.Route (P : Setup G v x l f c) (L : List (K G v x l c))
    (a : Bits G v x l c) : K G v x l c → Bool → K G v x l c → Bool → Prop where
  | edge {i j : K G v x l c} {b d : Bool} : P.Wire L a i b j d → P.Route L a i b j d
  | join {i j k : K G v x l c} {b d e : Bool} :
      P.Route L a i b j d → P.Route L a j d k e → P.Route L a i b k e

theorem Setup.route_iff (P : Setup G v x l f c) (sub : L ⊆ P.bc)
    (h : ∀ σ, Frozen L a σ → P.live σ) :
    P.Route L a i b j d ↔ ReturnOrder.Walk L P.out a i b j d := by
  constructor
  · intro path
    induction path with
    | edge e => exact .edge ((P.wire_iff sub h).mp e)
    | join _ _ left right => exact .join left right
  · intro path
    induction path with
    | edge e => exact .edge ((P.wire_iff sub h).mpr e)
    | join _ _ left right => exact .join left right

theorem Setup.negative_route (P : Setup G v x l f c) (sub : L ⊆ P.bc)
    (h : ∀ σ, Frozen L a σ → P.live σ)
    (miss : ∀ σ, Frozen L a σ → ¬ ∀ i ∈ L, P.out σ i = σ i) :
    ∃ i ∈ L, ∃ b, P.Route L a i b i (!b) := by
  obtain ⟨i,mi,b,path⟩ := ReturnOrder.negative L P.out a miss
  exact ⟨i,mi,b,(P.route_iff sub h).mpr path⟩


/-- 在冻结一切 AD 位的任意切片内，若没有负闭路，回填算法给出的同一份
    输入不可能连续两轮受阻。 -/
theorem Setup.exit_of_order (P : Setup G v x l f c) (disk : Ten.Disk (cut G v).edge x)
    (good : NoNegative P.bc P.out a) :
    ∃ σ, Frozen P.bc a σ ∧ P.exitAt σ := by
  obtain ⟨s,hs,ok⟩ := ReturnOrder.fixed P.bc P.out a good
  refine ⟨s,hs,P.exit_of_dead ?_⟩
  intro live
  obtain ⟨j,mj,diff⟩ := P.return_changes disk live
  exact diff (ok j mj)

theorem Setup.exit_of_ranked (P : Setup G v x l f c) (disk : Ten.Disk (cut G v).edge x)
    {rank : K G v x l c → Nat} {phase : K G v x l c → Bool}
    (ok : Ranked P.bc P.out a rank phase) :
    ∃ σ, Frozen P.bc a σ ∧ P.exitAt σ :=
  P.exit_of_order disk ok.no_negative

theorem Setup.route_or_exit (P : Setup G v x l f c) (disk : Ten.Disk (cut G v).edge x)
    (a : Bits G v x l c) :
    (∃ i ∈ P.bc, ∃ b, P.Route P.bc a i b i (!b)) ∨
      ∃ σ, Frozen P.bc a σ ∧ P.exitAt σ := by
  by_cases h : ∀ σ, Frozen P.bc a σ → P.live σ
  · apply Or.inl
    apply P.negative_route (fun _ m => m) h
    intro σ fr same
    obtain ⟨i,mi,diff⟩ := P.return_changes disk (h σ fr)
    exact diff (same i mi)
  · obtain ⟨σ,fail⟩ := not_forall.mp h
    obtain ⟨fr,stop⟩ := Classical.not_imp.mp fail
    exact Or.inr ⟨σ,fr,P.exit_of_dead stop⟩

/-- 只对真正走完两轮的成对起点核验方向与层号，提前退出者无需指定输出。 -/
theorem Setup.exit_of_wire_rank (P : Setup G v x l f c) (disk : Ten.Disk (cut G v).edge x)
    (rank : K G v x l c → Nat) (phase : K G v x l c → Bool)
    (check : ∀ i b j d, P.Wire P.bc a i b j d →
      rank i < rank j ∨ (rank i = rank j ∧ (b ^^ phase i) = (d ^^ phase j))) :
    ∃ σ, Frozen P.bc a σ ∧ P.exitAt σ := by
  apply byContradiction
  intro miss
  have all : ∀ σ, Frozen P.bc a σ → P.live σ := by
    intro s fr
    exact byContradiction fun stop => miss ⟨s,fr,P.exit_of_dead stop⟩
  apply miss
  exact P.exit_of_ranked disk (rank := rank) (phase := phase)
    (fun i b j d h => check i b j d ((P.wire_iff (fun _ m => m) all).mpr h))

end Xinghan.Joint
