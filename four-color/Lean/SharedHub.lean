import SharedClock
import CoherentSquare

/-!
# 同侧的非零四角环不能有公共邻点

0、7 同侧时，若环和非零，两个 D 对角点在时刻 3 分别是 D 和 A。
后者下一时刻为 D，因而没有被根分量命中。两者的公共邻点在时刻 3
只能为 B 或 C，时刻 4 必为 C 或 A。这会将另一对角线的两个 AC 点
连起来，迫使它们的命中状态一致。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runRole runHit paletteAt)
open Xinghan.Twin (K)
open Xinghan.Ten (stamp Clock Sparse Pair Avoid winding)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {u z : V}
  {σ : Bits G v x l c} {i : K G v x l c}

def AC (a : Ink) : Prop := a = A ∨ a = C

theorem ac_transition {a b : Ink} {hit : Prop} (atStep : Roles.Step a b hit)
    (ink : AC a) : hit ↔ ((a = C) ↔ (b = D)) := by
  by_cases h : hit
  · rcases Roles.touched atStep h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [h]
  · have e : b = Shadow.rev a := by simpa [Roles.Step,h] using atStep
    rcases ink with rfl|rfl <;> simp [h,e,Shadow.rev]

theorem Setup.history_ink (P : Setup G v x l f c) (h : P.live σ) (n : Ten.Time)
    (lt : n.val < 5) (u : V) :
    paletteAt f n.val (P.history σ u n) = Fixed.run5 G v x f (P.start σ) n.val u := by
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  rw [Setup.history,Ten.tape,Ten.weave,ite_eq_left lt]
  exact Fixed.role5_spec P.wheel s.1 ch h.1 n.val (by omega) u

theorem Setup.adj_hits (P : Setup G v x l f c) (h : P.live σ) (n : Ten.Time)
    (lt : n.val < 5) (e : (cut G v).edge u z) (ink : AC (P.history σ z n))
    (hit : runHit G v x f (P.start σ) n.val u) : runHit G v x f (P.start σ) n.val z := by
  apply hit.step (.inl e)
  unfold Kempe.Two
  rw [← P.history_ink h n lt z]
  exact ink.imp (congrArg _) (congrArg _)

theorem Setup.hist_ne (P : Setup G v x l f c) (h : P.live σ)
    (e : (cut G v).edge u z) (n : Ten.Time) : P.history σ u n ≠ P.history σ z n := by
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  obtain ⟨hd,sd⟩ := Fixed.back5_valid P.wheel P.finite s.1 ch h.1
  exact Ten.tape_edge P.wheel s.1 ch h.1 hd (Twin.chart_of_same ch sd) h.2 e n

theorem Setup.step_three (P : Setup G v x l f c) (h : P.live σ) (a : V) :
    Roles.Step (P.history σ a 3) (P.history σ a 4) (runHit G v x f (P.start σ) 3 a) := by
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  exact Fixed.role5_step P.wheel s.1 ch h.1 a 3 (by decide)

theorem Setup.step_four (P : Setup G v x l f c) (h : P.live σ) (mem : u ∈ l) :
    Roles.Step (P.history σ u 4) (P.history σ u 5) (runHit G v x f (P.start σ) 4 u) := by
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  obtain ⟨hd,sd⟩ := Fixed.back5_valid P.wheel P.finite s.1 ch h.1
  have half := Ten.role_join P.wheel hd (Twin.chart_of_same ch sd) h.2 rfl mem
  have step := Fixed.role5_step P.wheel s.1 ch h.1 u 4 (by decide)
  rw [half] at step
  exact step

theorem Setup.ad_stay (P : Setup G v x l f c) (h : P.live σ) (e : P.collar i u z) :
    P.last σ u = P.start σ u ↔
      ((stamp (P.history σ u) 0 ↔ stamp (P.history σ u) 7) ↔ runHit G v x f (P.half σ) 4 u) := by
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  obtain ⟨hd,sd⟩ := Fixed.back5_valid P.wheel P.finite s.1 ch h.1
  have step : Roles.Step (P.history σ u 9) (runRole G v x f (P.half σ) 5 u)
      (runHit G v x f (P.half σ) 4 u) :=
    Fixed.role5_step P.wheel hd (Twin.chart_of_same ch sd) h.2 u 4 (by decide)
  have first : f (P.history σ u 0) = P.start σ u := P.history_ink h 0 (by decide) _
  have last : f (runRole G v x f (P.half σ) 5 u) = P.last σ u :=
    (ite_eq_left (P.finite.2 _ _ e.2.2.1).1).symm
  have nd (k) (eq : P.history σ u 0 = k) (bk : (f k).1 = (f B).1) : False := by
    rw [eq] at first
    exact e.1 ((congrArg Prod.fst first.symm).trans bk)
  have old : P.history σ u 0 = A ∨ P.history σ u 0 = D := by
    cases eq : P.history σ u 0 with
    | A => exact Or.inl rfl
    | D => exact Or.inr rfl
    | B => exact (nd B eq rfl).elim
    | C => exact (nd C eq P.pair.symm).elim
  have clock := P.collar_clock h e
  have prev : AC (P.history σ u 9) := by
    have db : P.history σ u 0 = B ↔ P.history σ u 9 = D := (clock 9).1
    have bc : P.history σ u 0 = C ↔ P.history σ u 9 = B := (clock 9).2
    unfold AC
    cases w : P.history σ u 9 <;> simp_all only [or_true,true_or] <;>
      rcases old with g|g <;> simp [g] at db bc
  have k : P.history σ u 9 = C ↔ stamp (P.history σ u) 7 := (clock.marks 7).1
  have eq : ∀ a b, f a = f b ↔ a = b := fun _ _ => ⟨fun t => ch.separate t,congrArg f⟩
  rw [← last,← first,eq,← k,ac_transition step prev]
  change (_ = _) ↔ (((P.history σ u 0 = D) ↔ _) ↔ _)
  rcases old with g|g <;> rcases prev with j|j <;>
    rw [g] <;> rw [j] at step ⊢ <;> unfold Roles.Step at step <;> split at step <;>
    simp [Shadow.rev] at step <;> simp [step]

/-- 时刻 3 的 D、A 对角限制任意公共邻点。 -/
theorem Setup.hub_ac (P : Setup G v x l f c) (h : P.live σ) {a d y : V}
    (ay : (cut G v).edge a y) (dy : (cut G v).edge d y)
    (d0 : stamp (P.history σ d) 0) (dc : Clock (P.history σ d))
    (da : stamp (P.history σ a) 3) (dd : stamp (P.history σ d) 4) :
    AC (P.history σ y 4) := by
  have go := P.step_three h d
  change P.history σ d 4 = D at dd
  have back : P.history σ d 3 = A ∨ P.history σ d 3 = C := by
    rw [dd] at go
    unfold Roles.Step at go
    split at go
    · right; simpa using go
    · cases e : P.history σ d 3 <;> simp [e,Shadow.rev] at go ⊢
  have notC : P.history σ d 3 ≠ C := by
    intro ec
    have one : stamp (P.history σ d) 1 := (dc.marks 1).1.mp ec
    exact (dc.sparse 0 d0).1 one
  have ad := back.resolve_right notC
  have untouched : ¬ runHit G v x f (P.start σ) 3 d := fun active =>
    (ac_transition go (Or.inl ad)).mp active |>.mpr dd |>.symm.trans ad |> fun bad => nomatch bad
  have ny := P.hist_ne h ay 3
  have uy := P.hist_ne h dy 3
  have sy := P.step_three h y
  change P.history σ a 3 = D at da
  rw [da] at ny
  rw [ad] at uy
  have miss : ¬ runHit G v x f (P.start σ) 3 y :=
    fun m => untouched (P.adj_hits h 3 (by decide) ((cut G v).symm dy) (.inl ad) m)
  have ey : P.history σ y 4 = Shadow.rev (P.history σ y 3) := by
    simpa [Roles.Step,miss] using sy
  unfold AC
  rw [ey]
  cases e : P.history σ y 3 <;> simp [e,Shadow.rev] at ny uy ⊢

theorem Setup.corner_hit (P : Setup G v x l f c) (h : P.live σ)
    (e : P.collar i u z) (off3 : ¬ stamp (P.history σ u) 3)
    (off4 : ¬ stamp (P.history σ u) 4) :
    AC (P.history σ u 4) ∧ (runHit G v x f (P.start σ) 4 u ↔
      (stamp (P.history σ u) 2 ↔ stamp (P.history σ u) 5)) := by
  have clock := P.collar_clock h e
  have db : P.history σ u 4 = B ↔ stamp (P.history σ u) 3 := (clock.marks 2).2
  have cd : P.history σ u 4 = C ↔ stamp (P.history σ u) 2 := (clock.marks 2).1
  have nb := mt db.mp off3
  have nd : P.history σ u 4 ≠ D := off4
  have active : AC (P.history σ u 4) := by
    unfold AC
    cases eq : P.history σ u 4 <;> simp [eq] at nb nd ⊢
  refine ⟨active,?_⟩
  rw [ac_transition (P.step_four h (P.finite.2 _ _ e.2.2.1).1) active,cd]
  rfl

theorem Setup.no_shared_hub (P : Setup G v x l f c) (h : P.live σ)
    {a b d e y : V} (ab : P.collar i a b) (bd : P.collar i b d)
    (de : P.collar i d e) (ea : P.collar i e a)
    (a₀ : stamp (P.history σ a) 0) (a₇ : stamp (P.history σ a) 7)
    (ay : (cut G v).edge a y) (by' : (cut G v).edge b y)
    (dy : (cut G v).edge d y) (ey : (cut G v).edge e y) :
    P.weight σ a b + P.weight σ b d + P.weight σ d e + P.weight σ e a = 0 := by
  apply byContradiction
  intro ne
  have uv := P.collar_pair h ab
  have vw := P.collar_pair h bd
  have wx := P.collar_pair h de
  have xu := P.collar_pair h ea
  have au := P.collar_avoid h ab
  have av := P.collar_avoid h bd
  have aw := P.collar_avoid h de
  have ax := P.collar_avoid h ea
  have d₀ := (Ten.same_side_other uv vw av aw a₀ a₇).1
  obtain ⟨mid,diff⟩ := Ten.same_side_split
    (P.collar_clock h ab).sparse (P.collar_clock h bd).sparse
    (P.collar_clock h de).sparse (P.collar_clock h ea).sparse
    uv vw wx xu au av aw ax a₀ a₇ ne
  have cy : AC (P.history σ y 4) := by
    rcases mid with ⟨m,n⟩|⟨m,n⟩
    · exact P.hub_ac h ay dy d₀ (P.collar_clock h de) m n
    · exact P.hub_ac h dy ay a₀ (P.collar_clock h ab) n m
  have outside (k : Ten.Time) (on : stamp (P.history σ a) k ∨ stamp (P.history σ d) k) :
      ¬ stamp (P.history σ b) k ∧ ¬ stamp (P.history σ e) k := by
    rcases on with m|m
    · exact ⟨uv.1 k m,(Ten.reverse_pair xu).1 k m⟩
    · exact ⟨(Ten.reverse_pair vw).1 k m,wx.1 k m⟩
  have off3 := outside 3 (mid.imp And.left And.right)
  have off4 := outside 4 (mid.imp And.right And.left).symm
  obtain ⟨cb,hb⟩ := P.corner_hit h bd off3.1 off4.1
  obtain ⟨ce,he⟩ := P.corner_hit h ea off3.2 off4.2
  apply diff
  rw [← hb,← he]
  exact ⟨fun act => P.adj_hits h 4 (by decide) ((cut G v).symm ey) ce
            (P.adj_hits h 4 (by decide) by' cy act),
         fun act => P.adj_hits h 4 (by decide) ((cut G v).symm by') cb
            (P.adj_hits h 4 (by decide) ey cy act)⟩

end Xinghan.Joint
