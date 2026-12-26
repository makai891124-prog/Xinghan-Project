import CoherentFace

/-!
# 冻结、局部标定与有符号的整数传递

任一出口都可由 Setup.wins 接回 DoubleUse。所有结论保留 Setup 和
有向三角面抵消证书的前提。此处没有把它们从任意平面图中无条件取出。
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

open Xinghan.Clauses (Avoids)
variable {zs : List (Gauge (K G v x l c))} {t : Outside L → Bool}

theorem Setup.budget_exit (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (bc : L ⊆ P.bc)
    (bound : P.budget fs L a q) (ok : Avoids (P.badEvents L rank phase) a) :
    ∃ s, Frozen L a s ∧ P.exitAt s := by
  obtain ⟨s,fr,win|⟨live,fixed⟩⟩ := P.freeze_agree bc ok
  · exact ⟨s,fr,win⟩
  obtain ⟨k,m,pos⟩ := P.excess live surface bound fr
  rw [P.net_zero fs (fixed _ m)] at pos
  exact (Int.not_lt_of_ge (bound.1 k m) pos).elim

/-- 除 j 外的 BC 位都保留。容斥系数检验只需在冻结参数上进行。 -/
theorem Setup.square_frozen_exit (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (bc : L ⊆ P.bc)
    (mj : j ∈ P.bc) (sq : P.square fs j) (rest : ∀ k ∈ P.bc, k ≠ j → k ∈ L)
    (sig : SignCube.response (P.params L) t (P.obstacles L zs) ≠ 0) :
    ∃ g : Outside L → Bool, ∃ z ∈ zs, Avoids (P.badEvents L z.1 z.2) (extend L g) ∧
      ∃ s, Frozen L (extend L g) s ∧ P.exitAt s := by
  obtain ⟨g,h⟩ := SignCube.response_exit (P.params_nd L) (P.params_all L) sig
  obtain ⟨z,m,ok⟩ := (P.obstacles_iff L zs g).mp h
  exact ⟨g,z,m,ok,P.budget_exit surface bc (P.freeze_square surface mj sq rest _) ok⟩

/-- 可只在一个非空闭集内标定。真实输出和额度输出二者之一相容即可。 -/
theorem Setup.zone_exit (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (bound : P.budget fs L a q)
    (init : ∃ s, T s) (fr : ∀ s, T s → Frozen L a s)
    (closed : ∀ s, T s → ∀ i ∈ L, T (fire P.out s i))
    (ok : LocalRanked L P.out T rank phase ∨ LocalRanked L (P.pulse fs q) T rank phase) :
    ∃ s, T s ∧ P.exitAt s := by
  apply byContradiction
  intro no
  have live (s) (m : T s) : P.live s := byContradiction fun h => no ⟨s,m,P.exit_of_dead h⟩
  rcases ok with actual|gated
  · obtain ⟨s,hs,fixed⟩ := local_fixed init fr closed actual
    obtain ⟨k,m,pos⟩ := P.excess (live s hs) surface bound (fr s hs)
    rw [P.net_zero fs (fixed _ m)] at pos
    exact Int.not_lt_of_ge (bound.1 k m) pos
  have shut (s) (m : T s) (i) (mi : i ∈ L) : T (fire (P.pulse fs q) s i) := by
    by_cases go : s i ≠ P.pulse fs q s i
    · rw [fire,P.pulse_out (bound.1 i mi) go]
      exact closed s m i mi
    have eq : fire (P.pulse fs q) s i = s := by
      funext j
      by_cases e : j = i
      · subst j; rw [fire,set_at]; exact (not_not.mp go).symm
      · exact set_off _ _ e
    rwa [eq]
  obtain ⟨s,hs,fixed⟩ := local_fixed init fr shut gated
  exact P.pulse_miss (live s hs) surface bound (fr s hs) fixed

/-- 不预先指定层号与相位。要求每个全受阻可达实际终区自身或其中一份额度子区可标定。 -/
theorem Setup.calibrated_exit (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (bc : L ⊆ P.bc)
    (start : Frozen L a σ) (bound : P.budget fs L a q)
    (mark : ∀ T, P.zone L a σ T →
      (∃ r p, LocalRanked L P.out T r p) ∨
        ∃ U : Bits G v x l c → Prop, (∃ y, U y) ∧ (∀ y, U y → T y) ∧
          (∀ y, U y → ∀ i ∈ L, U (fire (P.pulse fs q) y i)) ∧
          ∃ r p, LocalRanked L (P.pulse fs q) U r p) :
    ∃ s, Frozen L a s ∧ P.exitAt s := by
  apply byContradiction
  intro no
  obtain ⟨U,inside,⟨_,_,_,path,_⟩,_⟩ :=
    P.paired_loops surface bc start (fun _ f e => no ⟨_,f,e⟩) ⟨_,bound⟩
  rcases mark _ inside with ⟨_,_,valid⟩|⟨S,init,sub,shut,_,_,valid⟩
  · exact valid.exclude path
  obtain ⟨_,fr,live,_⟩ := inside
  have frozen := fun y h => fr y (sub y h)
  obtain ⟨s,m,eq⟩ := local_fixed init frozen shut valid
  exact P.pulse_miss (live s (sub _ m)) surface bound (frozen _ m) eq


/-- 两个交叉差分在同一个角读出，各翻一次，没有重新选择背景位。 -/
noncomputable def Setup.crossNet (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (s : Bits G v x l c) (i j : K G v x l c) : Int :=
  (P.net fs (toggleAt i s) j - P.net fs s j) *
  (P.net fs (toggleAt j s) i - P.net fs s i)

theorem Setup.orbit_cross (P : Setup G v x l f c) (h : P.orbit4 fs T σ i j) :
    P.crossNet fs σ i j = -25 := by
  obtain ⟨_,_,_,_,_,_,si,_,sj,rj,_⟩ := h.1
  obtain ⟨_,_,_,_,_,_,_,_,yi,_⟩ := h.2.2.2
  rw [Setup.crossNet,rj,sj,yi,si]
  decide

/-- 用指定的相邻两份初态检查翻第 i 位是否激活 j。 -/
def Setup.cornerStep (P : Setup G v x l f c) (s : Bits G v x l c) (i j : K G v x l c) :=
  s i ≠ toggleAt i s i ∧ toggleAt i s = fire P.out s i ∧
    s j = P.out s j ∧ toggleAt i s j ≠ P.out (toggleAt i s) j

theorem Setup.arc_corner (P : Setup G v x l f c) (h : P.arc fs T σ (toggleAt i σ) i j) :
    P.cornerStep σ i j := by
  obtain ⟨_,_,upd,diff,_,_,_,_,_,_,_,_,old,new⟩ := h
  exact ⟨diff,upd,old,new⟩

/-- 只标定同一二位面上由 s 开始的两条连续激活边。相位可随面和起角改变。 -/
def Setup.faceMark (P : Setup G v x l f c)
    (s : Bits G v x l c) (i j : K G v x l c) : Prop :=
  ∃ p q : Bool,
    (P.cornerStep s i j → (s i ^^ p) = (s j ^^ q)) ∧
    (P.cornerStep (toggleAt i s) j i → (s j ^^ q) = ((!s i) ^^ p))

theorem Setup.orbit_unmarked (P : Setup G v x l f c)
    (h : P.orbit4 fs T σ i j) : ¬ P.faceMark σ i j := by
  have e := P.arc_corner h.1
  have g := P.arc_corner h.2.1
  rintro ⟨p,_,first,second⟩
  have eq := (first e).trans (second g)
  cases e' : σ i <;> cases p <;> simp [e'] at eq

/-- 在四位以内，若无真实即时回翻，只需找到一个锚点 i，在穿过它的每个
    局部检验中，或排除整数积 −25，或给出两条有向边的相容标定。
    即可从任意这样一个非空闭集中取到出口。 -/
theorem Setup.anchor_exit (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (square : ∀ i ∈ P.bc, P.square fs i)
    (init : ∃ s, T s) (closed : ∀ s, T s → ∀ i ∈ P.bc, T (fire P.out s i))
    (no : ∀ i ∈ P.bc, ∀ b, ¬ Edge P.bc P.out T i b i (!b))
    (few : P.bc.length ≤ 4) (mi : i ∈ P.bc)
    (mark : ∀ j ∈ P.bc, j ≠ i → ∀ s, T s →
      P.crossNet fs s i j ≠ -25 ∨ P.faceMark s i j) :
    ∃ s, T s ∧ P.exitAt s := by
  apply byContradiction
  intro blocked
  have live (s) (m : T s) : P.live s :=
    byContradiction fun h => blocked ⟨s,m,P.exit_of_dead h⟩
  have four := Nat.le_antisymm few (P.square_density surface square init live closed no).1
  obtain ⟨j,mj,ne,s,hs,cycle,_⟩ := P.square_orbit surface square init live closed no four mi
  exact (mark _ mj ne _ hs).elim (fun h => h (P.orbit_cross cycle)) (P.orbit_unmarked cycle)


end Xinghan.Joint
