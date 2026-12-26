import TenChain
import TenLift
import StarSignal
import TwinSignal

/-!
# 两张 BC 读数上的十步检验

给定三角面有向抵消证书，两圈都受阻迫使某个自由 BC 分量翻转。
在没有这种分量的块上，至迟换到对面一块就有正的五步出口系数。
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
variable {m n : V → Bool}

theorem two_laps_cell (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (pair : (f B).1 = (f C).1)
    (two : BitFiber.TwoMasks (cut G v).edge (lanePin x l) c m n)
    (jam : Stuck5 G v x f c) (jamd : Stuck5 G v x f (back5 G v x f c l)) :
    Cell (cut G v).edge (lanePin x l) c (back5 G v x f (back5 G v x f c l) l) := by
  let a := back5 G v x f c l
  let b := back5 G v x f a l
  obtain ⟨ha,sa⟩ := Fixed.back5_valid w hs hc ch jam
  have cha := chart_of_same ch sa
  obtain ⟨hb,sb⟩ := Fixed.back5_valid w hs ha cha jamd
  have sc : Same (lanePin x l) c b := fun i h => (sb i h).trans (sa i h)
  obtain ⟨⟨i,_,ni⟩,_⟩ := endpoint_loss w hs hc ch pair jam
  obtain ⟨⟨j,_,nj⟩,_⟩ := endpoint_loss w hs ha cha pair jamd
  have ac : mask a ≠ mask c := fun eq => ni (congrFun eq i)
  have ba : mask b ≠ mask a := fun eq => nj (congrFun eq j)
  refine ⟨hb,sc,?_⟩
  change mask b = mask c
  have yc : mask c = m ∨ mask c = n := two c hc (fun _ _ => rfl)
  have ya : mask a = m ∨ mask a = n := two a ha sa
  have yb : mask b = m ∨ mask b = n := two b hb sc
  rcases ya with e|e
  · exact (yb.resolve_left (fun g => ba (g.trans e.symm))).trans
      (yc.resolve_left (fun g => ac (e.trans g.symm))).symm
  · exact (yb.resolve_right (fun g => ba (g.trans e.symm))).trans
      (yc.resolve_right (fun g => ac (e.trans g.symm))).symm

theorem needs_free_bc (disk : Ten.Disk (cut G v).edge x)
    (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (pair : (f B).1 = (f C).1)
    (two : BitFiber.TwoMasks (cut G v).edge (lanePin x l) c m n)
    (jam : Stuck5 G v x f c) (jamd : Stuck5 G v x f (back5 G v x f c l)) :
    ∃ i, Two c (f B) (f C) i ∧ Free (cut G v).edge (lanePin x l) c i ∧
      back5 G v x f (back5 G v x f c l) l i ≠ c i := by
  let b := back5 G v x f (back5 G v x f c l) l
  have cell := two_laps_cell w hs hc ch pair two jam jamd
  apply byContradiction
  intro no
  apply Ten.no_ten_bc Ten.integer_lift disk w hs hc ch jam jamd
  intro i
  have h : (b i).1 = (c i).1 := congrFun cell.2.2 i
  by_cases e : (c i).1 = (f B).1
  · have hit : Two c (f B) (f C) i := Fixed.two_in_one_bit (f B) (f C) (c i)
      (fun g => nomatch ch.separate g) pair e
    have eq : b i = c i := by
      apply byContradiction
      intro ne
      have nf : ¬ Free (cut G v).edge (lanePin x l) c i := fun g => no ⟨i,hit,g,ne⟩
      apply ne
      simpa [realize,tag,nf,BitFiber.read,change] using (congrFun (recover hc cell) i).symm
    rw [show back5 G v x f (back5 G v x f c l) l i = c i from eq]
    exact ⟨Iff.rfl,Iff.rfl⟩
  · exact ⟨⟨fun g => (e (h.symm.trans (congrArg Prod.fst g))).elim,
        fun g => (e (congrArg Prod.fst g)).elim⟩,
      ⟨fun g => (e (h.symm.trans ((congrArg Prod.fst g).trans pair.symm))).elim,
        fun g => (e ((congrArg Prod.fst g).trans pair.symm)).elim⟩⟩


def Signal (G : Graph V) (v : V) (x : Seat → V) (l : List V) (f : Ink → Color)
    (c : V → Color) : Prop :=
  0 < response (ids (laneSupport x l) (cut G v).edge c) (fun _ => false)
    (traceTests G v x l f c)

theorem clear_signal (hs : Supports (cut G v) l) (hc : Good G v c)
    (clear : ¬ Stuck5 G v x f c) : Signal G v x l f c := by
  have h : Cell (cut G v).edge (lanePin x l) c c := ⟨hc,fun _ _ => rfl,rfl⟩
  obtain ⟨σ,e,_⟩ := (code_iff hc).mp h
  exact (SignCube.response_positive (ids_nd _ _ _) (ids_all _ _ _) _).mpr
    ⟨σ,(avoids_trace hs σ).mpr (by rwa [e])⟩

def Witness (G : Graph V) (v : V) (x : Seat → V) (l : List V) (f : Ink → Color)
    (c : V → Color) : Prop :=
  (∃ i, FirstExit G v x f c i) ∧ Signal G v x l f c ∧ DoubleUse G v

theorem first_witness (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (clear : ¬ Stuck5 G v x f c) :
    Witness G v x l f c := by
  obtain ⟨i,h⟩ := first_exit clear
  exact ⟨⟨i,h⟩,clear_signal hs hc clear,first_wins w hc ch h⟩

/-- 若起点的所有 BC 分量都已固定，起点或第一次回返就给出正系数。 -/
theorem ten_signal (disk : Ten.Disk (cut G v).edge x)
    (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (pair : (f B).1 = (f C).1)
    (two : BitFiber.TwoMasks (cut G v).edge (lanePin x l) c m n)
    (lock : ∀ i, Two c (f B) (f C) i → ¬ Free (cut G v).edge (lanePin x l) c i) :
    Witness G v x l f c ∨ (Stuck5 G v x f c ∧ Witness G v x l f (back5 G v x f c l)) := by
  by_cases j : Stuck5 G v x f c
  · obtain ⟨hd,sd⟩ := Fixed.back5_valid w hs hc ch j
    refine Or.inr ⟨j,first_witness w hs hd (chart_of_same ch sd) ?_⟩
    intro jd
    obtain ⟨i,a,b,_⟩ := needs_free_bc disk w hs hc ch pair two j jd
    exact lock i a b
  · exact Or.inl (first_witness w hs hc ch j)

/-- 即使没有给 BC 读数，两份实现也足够。在初态、五步、十步三个时刻
    相邻者第一位不同，三角面又禁止首尾相同。 -/
theorem two_realizations (disk : Ten.Disk (cut G v).edge x)
    (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (pair : (f B).1 = (f C).1)
    (only : ∀ y, Good G v y → Same (lanePin x l) c y → y = c ∨ y = d) :
    Witness G v x l f c ∨ (Stuck5 G v x f c ∧ Witness G v x l f (back5 G v x f c l)) := by
  by_cases j : Stuck5 G v x f c
  · obtain ⟨ha,sa⟩ := Fixed.back5_valid w hs hc ch j
    have cha := chart_of_same ch sa
    refine Or.inr ⟨j,first_witness w hs ha cha ?_⟩
    intro jd
    obtain ⟨hb,sb⟩ := Fixed.back5_valid w hs ha cha jd
    obtain ⟨⟨i,_,ni⟩,_⟩ := endpoint_loss w hs hc ch pair j
    obtain ⟨⟨k,_,nk⟩,_⟩ := endpoint_loss w hs ha cha pair jd
    have eq := (only _ ha sa).resolve_left (fun e => ni (congrFun (congrArg mask e) i))
    apply Ten.no_ten Ten.integer_lift disk w hs hc ch j jd
    exact (only _ hb (fun u h => (sb u h).trans (sa u h))).resolve_right
      (fun e => nk (congrFun (congrArg mask (e.trans eq.symm)) k))
  · exact Or.inl (first_witness w hs hc ch j)



/-- 一旦整张同边界表都没有正的常数项，下述限制必须在同一份数据上同时成立。
    可对任意起点 c 重用，不需要先知道另一块的代表。 -/
theorem joint_obstruction (disk : Ten.Disk (cut G v).edge x)
    (w : Wheel G v x) (hs : Supports (cut G v) l)
    (hc : Good G v c) (ch : Chart (c ∘ x) p f) (pair : (f B).1 = (f C).1)
    (two : BitFiber.TwoMasks (cut G v).edge (lanePin x l) c m n)
    (silent : ∀ y, Good G v y → Same (lanePin x l) c y → ¬ Signal G v x l f y) :
    let L := ids (laneSupport x l) (cut G v).edge c
    let T := traceTests G v x l f c
    let a := back5 G v x f c l
    (∀ y ∈ RimCell G v x l c, ∀ r₀ : Reading, r₀ ≠ .fst →
        freeCount (laneSupport x l) (cut G v).edge y r₀ = 0) ∧
    (∃ M, M.Sublist T ∧ M.Nodup ∧ ¬ Clauses.Exit M ∧ Clauses.Irredundant M ∧
        Sieve.count L (fun i => Clauses.Used i M) < M.length) ∧
    (∀ i, ¬ AtQ G v x l c i) ∧ Stuck5 G v x f c ∧ Stuck5 G v x f a ∧
    Cell (cut G v).edge (lanePin x l) c (back5 G v x f a l) ∧
    ∃ i, Two c (f B) (f C) i ∧ Free (cut G v).edge (lanePin x l) c i ∧
      back5 G v x f a l i ≠ c i := by
  intro L T a
  have sc := silent c hc (fun _ _ => rfl)
  have j : Stuck5 G v x f c := byContradiction fun ng => sc (clear_signal hs hc ng)
  obtain ⟨ha,sa⟩ := Fixed.back5_valid w hs hc ch j
  have ja : Stuck5 G v x f a := byContradiction fun ng => silent a ha sa (clear_signal hs ha ng)
  have nd := ids_nd (laneSupport x l) (cut G v).edge c
  have all := ids_all (laneSupport x l) (cut G v).edge c
  have zero : ∀ t, response L t T = 0 := (SignCube.response_zero_iff nd all T).mpr
    (fun ex => sc ((SignCube.response_positive nd all T).mpr ex))
  obtain ⟨rigid,core⟩ := zero_rigid w hs hc ch pair two nd all zero
  refine ⟨rigid,core,?_,j,ja,two_laps_cell w hs hc ch pair two j ja,
    needs_free_bc disk w hs hc ch pair two j ja⟩
  intro i hit
  obtain ⟨⟨k,_,ne⟩,_⟩ := endpoint_loss w hs hc ch pair j
  have neq : mask a ≠ mask c := fun eq => ne (congrFun eq k)
  have sp : Split G v x l c a := by
    intro z hz sz
    rcases two c hc (fun _ _ => rfl) with e|e
    · have g := (two a ha sa).resolve_left (fun h => neq (h.trans e.symm))
      exact (two z hz sz).imp (fun h => h.trans e.symm) (fun h => h.trans g.symm)
    · have g := (two a ha sa).resolve_right (fun h => neq (h.trans e.symm))
      exact (two z hz sz).symm.imp (fun h => h.trans e.symm) (fun h => h.trans g.symm)
  let t : K G v x l c → Bool := fun z => decide (z = i)
  apply q_response_nonzero w hs hc ha ch pair sa sp (t := t) ⟨i,by simp [t]⟩
    _ ⟨c,self_mem hc x l,j⟩ (zero t)
  intro z hz
  have eq : z = i := of_decide_eq_true hz
  exact eq.symm ▸ hit


end Xinghan.Twin
