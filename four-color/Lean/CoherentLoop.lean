import CoherentWire
import CoherentPulse
import CoherentCircuit
import CoherentTrace

/-!
# 两个层次的方向传播

真实映射 out 与额度映射 pulse 同用一张起点表，后者只准更新部分真实活跃位。
二者的激活图可以不同。系数越过额度时，原始的 out 未必也刚刚改变。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph Supports cut DoubleUse)
open Xinghan.Shadow (Seat Ink Chart)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Two)
open Xinghan.BitFiber
open Xinghan.Fixed (Wheel Good Stuck5 back5 lanePin laneSupport switchCube)
open Xinghan.Twin (K)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {u z : V}

variable {P : Setup G v x l f c} {σ τ : Bits G v x l c} {i : K G v x l c}

open Xinghan.Flux (Surface)
variable {fs : List (Ten.Face V)} {a : Bits G v x l c} {L : List (K G v x l c)}
  {j : K G v x l c} {b d : Bool}

open Xinghan.ReturnOrder (Frozen set_at set_off)
open Xinghan.CoherentTrap (fire Edge)
variable {T : Bits G v x l c → Prop} {q : K G v x l c → Int}
open Xinghan.CoherentTrap (Walk terminal terminal_negative)
variable {rank : K G v x l c → Nat} {phase : Bits G v x l c}

/-- 只取超过额度的更新，实际走到的仍是原始起点图中的状态。 -/
theorem Setup.underlying (P : Setup G v x l f c) (nn : ∀ i ∈ L, 0 ≤ q i)
    (path : CoherentTrap.Reach L (P.pulse fs q) σ τ) :
    CoherentTrap.Reach L P.out σ τ := by
  induction path with
  | refl => exact .refl
  | step prev m ne ih =>
    have eq := P.pulse_out (nn _ m) ne
    rw [fire,eq]
    rw [eq] at ne
    exact ih.step m ne

def Setup.jump (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ τ : Bits G v x l c) (i j : K G v x l c) : Prop :=
  P.net fs σ j ≠ P.net fs τ j ∧ P.signal σ τ i j ∧
  ∃ u es, Travel (P.collar j) u u es ∧ (es.map Prod.fst).Nodup ∧ P.detects σ τ i j es ∧
    ∃ k : Int, 0 < k ∧ lineSum (P.weight σ) es - lineSum (P.weight τ) es = 5 * k

theorem Setup.jump_of_ne (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (mi : i ∈ P.bc)
    (off : ∀ k, k ≠ i → σ k = τ k) (ne : σ i ≠ τ i)
    (diff : P.net fs σ j ≠ P.net fs τ j) : P.jump fs σ τ i j := by
  obtain ⟨r,es,path,nd,k,hk,gap⟩ := P.net_simple hs ht surface diff
  exact ⟨diff,P.net_signal hs ht surface mi off ne diff,r,es,path,nd,
    P.detect_on mi off ne path (by omega),k,hk,gap⟩

/-- 一次激活，或者有真实的立即回翻，或者同一起点对上源减少、目标增加。
    目标激活的记号取更新前该位的朝向。 -/
def Setup.transfer (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (L : List (K G v x l c)) (q : K G v x l c → Int) (T : Bits G v x l c → Prop)
    (i : K G v x l c) (b : Bool) (j : K G v x l c) (d : Bool) : Prop :=
  i ∈ L ∧ j ∈ L ∧ ∃ σ, let τ := fire P.out σ i
    T σ ∧ T τ ∧ σ i = b ∧ q i < P.net fs σ i ∧ τ i = !b ∧
    (∀ k, k ≠ i → σ k = τ k) ∧
    ((P.out τ i = b ∧ Edge L P.out T i b i (!b)) ∨
      (i ≠ j ∧ σ j = d ∧ τ j = d ∧ P.out τ j = !d ∧
       P.net fs τ i = 0 ∧ P.net fs τ i + 5 ≤ P.net fs σ i ∧
       P.net fs σ j ≤ q j ∧ q j < P.net fs τ j ∧ P.net fs σ j + 5 ≤ P.net fs τ j ∧
       P.jump fs σ τ i i ∧ P.jump fs σ τ i j))

theorem Setup.pulse_transfer (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (bc : L ⊆ P.bc) (nn : ∀ i ∈ L, 0 ≤ q i)
    (live : ∀ s, T s → P.live s) (e : Edge L (P.pulse fs q) T i b j d) :
    P.transfer fs L q T i b j d := by
  obtain ⟨mi,mj,s,hs,hf,bi,go,dj,change,stable⟩ := e
  have act := P.pulse_iff.mp go
  have eq := P.pulse_out (nn _ mi) go
  let r := fire P.out s i
  have update : fire (P.pulse fs q) s i = r := by unfold r fire; rw [eq]
  rw [update] at hf change
  have off : ∀ k, k ≠ i → s k = r k := fun _ n => (set_off _ _ n).symm
  have ri : r i = P.out s i := set_at _ _ _
  have diff : s i ≠ r i := by rwa [ri,← eq]
  have rev : r i = !b := by rw [← bi]; exact Bool.eq_not_of_ne (Ne.symm diff)
  refine ⟨mi,mj,s,hs,hf,bi,act,rev,off,?_⟩
  by_cases ret : P.out r i = b
  · left
    have start := ri.symm.trans rev
    refine ⟨ret,mi,mi,s,hs,hf,bi,by rwa [← eq],start,?_,.inl rfl⟩
    change P.out s i ≠ P.out r i
    simp [start,ret]
  have stay : P.out r i = r i := (Bool.eq_not_of_ne ret).trans rev.symm
  have loss := P.net_zero fs stay
  have ni := nn _ mi
  have drop : P.net fs r i < P.net fs s i := by omega
  have ij : i ≠ j := by
    intro same
    subst j
    apply change
    rw [eq,← ri]
    exact (show P.pulse fs q r i = r i by simp [Setup.pulse,loss,Int.not_lt_of_ge ni]).symm
  have stableJ := stable.resolve_left ij
  have before := stableJ.trans dj
  have after := (off _ (Ne.symm ij)).symm.trans before
  have ne : r j ≠ P.pulse fs q r j := by rwa [after,← dj]
  have rise := P.pulse_iff.mp ne
  have small : P.net fs s j ≤ q j := Int.le_of_not_gt fun h => P.pulse_iff.mpr h stableJ
  have up := Int.lt_of_le_of_lt small rise
  have newJ : P.out r j = !d := by
    rw [← P.pulse_out (nn _ mj) ne,← after]
    exact Bool.eq_not_of_ne (Ne.symm ne)
  have ls := live s hs
  have lr := live r hf
  exact .inr ⟨ij,before,after,newJ,loss,P.net_gap lr ls surface drop,small,rise,
    P.net_gap ls lr surface up,P.jump_of_ne ls lr surface (bc mi) off diff (Int.ne_of_gt drop),
    P.jump_of_ne ls lr surface (bc mi) off diff (Int.ne_of_lt up)⟩


/-- 在同一个实际互达闭集中，所有额度检验可各选一个更小的互达子集。 -/
def Setup.zone (P : Setup G v x l f c) (L : List (K G v x l c))
    (a σ : Bits G v x l c) (T : Bits G v x l c → Prop) :=
  (∃ s, T s) ∧ (∀ s, T s → Frozen L a s) ∧ (∀ s, T s → P.live s) ∧
  (∀ s, T s → ∀ i ∈ L, T (fire P.out s i)) ∧
  (∀ s, T s → CoherentTrap.Reach L P.out σ s) ∧
  ∀ s, T s → ∀ r, T r → CoherentTrap.Reach L P.out s r

theorem Setup.enclosed (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (bc : L ⊆ P.bc)
    (zone : P.zone L a σ T) (bound : P.budget fs L a q) :
    ∃ U : Bits G v x l c → Prop, (∃ y, U y) ∧ (∀ s, U s → T s) ∧
      (∀ s, U s → ∀ i ∈ L, U (fire (P.pulse fs q) s i)) ∧
      (∀ s, U s → ∀ r, U r → CoherentTrap.Reach L (P.pulse fs q) s r) ∧
      (∃ i ∈ L, ∃ b, Walk L (P.pulse fs q) U i b i (!b)) ∧
      (∀ i b j d, Edge L (P.pulse fs q) U i b j d → P.transfer fs L q U i b j d) ∧
      ∀ rank phase, ∃ i b j d, P.transfer fs L q U i b j d ∧
        Incompatible rank phase i b j d := by
  obtain ⟨⟨y,hy⟩,fr,live,closed,_⟩ := zone
  obtain ⟨U,init,frozen,cl,reach,conn⟩ := terminal L (P.pulse fs q) a y (fr _ hy)
  have sub (s) (hs : U s) : T s :=
    (P.underlying bound.1 (reach s hs)).closed closed hy
  have run (s) (hs : U s) := live s (sub s hs)
  obtain ⟨i,mi,b,w⟩ := terminal_negative L (P.pulse fs q) U init cl conn
    (fun s m => P.pulse_miss (run s m) surface bound (frozen s m))
  have link := fun i b j d => P.pulse_transfer (i := i) (b := b) (j := j) (d := d)
    surface bc bound.1 run
  refine ⟨U,init,sub,cl,conn,⟨i,mi,b,w⟩,link,?_⟩
  intro rank phase
  obtain ⟨k,p,m,r,e,bad⟩ := clash_of_walk rank phase w
  exact ⟨k,p,m,r,link _ _ _ _ e,bad⟩

/-- 先固定一个实际终区及其真实负闭路，再对所有允许的存量阈值检查传递。
    只在给定冻结参数内假设没有出口。 -/
theorem Setup.paired_loops (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (bc : L ⊆ P.bc)
    (start : Frozen L a σ) (no : ∀ s, Frozen L a s → ¬ P.exitAt s)
    (fund : ∃ q, P.budget fs L a q) :
    ∃ T, P.zone L a σ T ∧
      (∃ i ∈ L, ∃ b, Walk L P.out T i b i (!b) ∧ P.Route L a i b i (!b)) ∧
      (∀ i b j d, Edge L P.out T i b j d ↔ P.ActiveWire L a T i b j d) ∧
      ∀ q, P.budget fs L a q →
        ∃ U : Bits G v x l c → Prop, (∃ y, U y) ∧ (∀ s, U s → T s) ∧
          (∀ s, U s → ∀ r, U r → CoherentTrap.Reach L (P.pulse fs q) s r) ∧
          (∃ i ∈ L, ∃ b, Walk L (P.pulse fs q) U i b i (!b)) ∧
          ∀ i b j d, Edge L (P.pulse fs q) U i b j d → P.transfer fs L q U i b j d := by
  obtain ⟨q₀,cap⟩ := fund
  obtain ⟨U,init,fr,cl,reach,conn⟩ := terminal L P.out a σ start
  have live (s) (m : U s) : P.live s :=
    byContradiction fun dead => no _ (fr s m) (P.exit_of_dead dead)
  have miss (s) (m : U s) (fixed : ∀ i ∈ L, P.out s i = s i) : False := by
    obtain ⟨k,mk,ex⟩ := P.excess (live s m) surface cap (fr s m)
    rw [P.net_zero fs (fixed _ mk)] at ex
    exact Int.not_lt_of_ge (cap.1 k mk) ex
  obtain ⟨i,mi,b,w⟩ := terminal_negative L P.out U init cl conn miss
  have inside : P.zone L a σ U := ⟨init,fr,live,cl,reach,conn⟩
  refine ⟨U,inside,⟨i,mi,b,w,P.active_route bc fr live w⟩,
    fun _ _ _ _ => (P.active_wire_iff bc fr live).symm,?_⟩
  intro q bound
  obtain ⟨S,someS,sub,_,linked,path,prop,_⟩ := P.enclosed surface bc inside bound
  exact ⟨S,someS,sub,linked,path,prop⟩


end Xinghan.Joint
