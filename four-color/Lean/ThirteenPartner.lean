import ThirteenPanel

/-! 在五步连接两端使用同一条十时刻记录。第二轮只要求合法，无需使任何分组复原。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit runRole paletteAt)
open Xinghan.Twin (K)
open Xinghan.Ten (Time Follows)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ : Bits G v x l c} {i j : K G v x l c} {u z w h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'}

theorem Panel.history_ink (P : Panel G v x l f c) (h : P.live σ) (n : Ten.Time)
    (lt : n.val < 5) (u : V) :
    paletteAt f n.val (P.history σ u n) = Fixed.run5 G v x f (P.start σ) n.val u := by
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  rw [Panel.history,Ten.tape,Ten.weave,ite_eq_left lt]
  exact Fixed.role5_spec P.wheel s.1 ch h.1 n.val (by omega) u

theorem Panel.hist_ne (P : Panel G v x l f c) (h : P.live σ)
    (e : (cut G v).edge u z) (n : Ten.Time) : P.history σ u n ≠ P.history σ z n := by
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  obtain ⟨hd,sd⟩ := Fixed.back5_valid P.wheel P.finite s.1 ch h.1
  exact Ten.tape_edge P.wheel s.1 ch h.1 hd (Twin.chart_of_same ch sd) h.2 e n

theorem Panel.step_four (P : Panel G v x l f c) (h : P.live σ) (mem : u ∈ l) :
    Roles.Step (P.history σ u 4) (P.history σ u 5) (runHit G v x f (P.start σ) 4 u) := by
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  obtain ⟨hd,sd⟩ := Fixed.back5_valid P.wheel P.finite s.1 ch h.1
  have half := Ten.role_join P.wheel hd (Twin.chart_of_same ch sd) h.2 rfl mem
  have step := Fixed.role5_step P.wheel s.1 ch h.1 u 4 (by decide)
  rw [half] at step
  exact step

theorem Panel.open_time (P : Panel G v x l f c) (h : P.live σ) (m : u ∈ l) :
    OpenTime (P.history σ u) := by
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  obtain ⟨hd,sd⟩ := Fixed.back5_valid P.wheel P.finite s.1 ch h.1
  have chd := Twin.chart_of_same ch sd
  intro n hn
  have step : (n+1).val = n.val+1 := by simp [Fin.val_add]; omega
  unfold Panel.history Ten.tape Ten.weave
  by_cases k : n.val < 4
  · rw [step,ite_eq_left (show n.val < 5 by omega),ite_eq_left (show n.val+1 < 5 by omega)]
    exact Ten.links (Fixed.role5_step P.wheel s.1 ch h.1 u n.val (by omega))
  by_cases eq : n.val = 4
  · have e : n = 4 := Fin.ext eq
    subst n
    change Follows (Fixed.runRole G v x f (P.start σ) 4 u)
      (Fixed.runRole G v x f (P.half σ) 0 u)
    rw [← Ten.role_join P.wheel (d := P.half σ) hd chd h.2 (c := P.start σ) rfl m]
    exact Ten.links (Fixed.role5_step P.wheel s.1 ch h.1 u 4 (by decide))
  rw [step,ite_eq_right (show ¬ n.val < 5 by omega),ite_eq_right (show ¬ n.val+1 < 5 by omega),
    show n.val+1-5 = n.val-5+1 by omega]
  exact Ten.links (Fixed.role5_step P.wheel hd chd h.2 u (n.val-5) (by omega))

theorem Panel.read_five (P : Panel G v x l f c) (hs : P.live σ) :
    f (P.history σ u 5) = P.half σ u := by
  have ⟨ok,pin⟩ := P.half_valid hs
  exact Fixed.role5_spec P.wheel ok (Twin.chart_of_same P.chart pin) hs.2 0 (by decide) u

/-!
# 只要求两端的单点取色集合被覆盖

不同顶点、不同颜色可以选不同的五步过程。active 保留其中每一次实际换色，
证明里只在同一次换色内部传递邻接和三角面约束。
-/

abbrev Panel.active (P : Panel G v x l f c) (_ : Panel G v x l f c') :=
  { σ : Bits G v x l c // mask (P.half σ) = mask c' }

def Panel.projects (P : Panel G v x l f c) (Q : Panel G v x l f c') :=
  Same (lanePin x l) c c' ∧
  (∀ u, ∀ σ, ∃ ξ : P.active Q, P.start ξ.val u = P.start σ u) ∧
  (∀ u, ∀ η, ∃ ξ : P.active Q, P.half ξ.val u = Q.start η u)

def Panel.partner (P : Panel G v x l f c) (Q : Panel G v x l f c') :=
  P.projects Q ∧ Q.projects P

theorem Panel.partner_rev (P : Panel G v x l f c) (dual : P.partner Q) : Q.partner P :=
  dual.symm

theorem Panel.mid_can (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (dual : P.partner Q) (u : V) (i : Ink) :
    Q.can u i ↔ ∃ ξ : P.active Q, P.history ξ.val u 5 = i := by
  constructor
  · rintro ⟨η,h⟩
    obtain ⟨ξ,k⟩ := dual.1.2.2 u η
    exact ⟨ξ,P.chart.separate ((P.read_five (P.all_live_of_bad bad ξ.val)).trans (k.trans h))⟩
  rintro ⟨ξ,h⟩
  have hs := P.all_live_of_bad bad ξ.val
  obtain ⟨ok,pin⟩ := P.half_valid hs
  have cell : Cell (cut G v).edge (lanePin x l) c' (P.half ξ.val) :=
    ⟨ok,fun j m => (pin j m).trans (dual.1.1 j m).symm,ξ.property⟩
  refine ⟨extract (cut G v).edge (lanePin x l) c' (P.half ξ.val),?_⟩
  unfold Panel.start
  rw [recover Q.proper cell,← P.read_five hs,h]

theorem Panel.zero_can (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (dual : P.partner Q) (u : V) (i : Ink) :
    P.can u i ↔ ∃ ξ : P.active Q, P.history ξ.val u 0 = i := by
  have read (ξ) : f (P.history ξ u 0) = P.start ξ u :=
    P.history_ink (P.all_live_of_bad bad ξ) 0 (by decide) u
  constructor
  · rintro ⟨σ,h⟩
    obtain ⟨ξ,k⟩ := dual.1.2.1 u σ
    exact ⟨ξ,P.chart.separate ((read _).trans (k.trans h))⟩
  rintro ⟨ξ,h⟩
  exact ⟨ξ.val,(read ξ.val).symm.trans (congrArg f h)⟩

theorem Panel.hit_four_reach (P : Panel G v x l f c) (hs : P.live σ)
    (hit : runHit G v x f (P.start σ) 4 w) :
    Reach (cut G v).edge (P.half σ) (x r) w := by
  have ok := valid (pin := lanePin x l) P.proper σ
  have walk : Walk (cut G v).edge (fun z => z ∈ l ∧ mask (P.half σ) z ≠ (f B).1) (x r) w :=
    (last_support P.wheel P.finite ok.1 (Twin.chart_of_same P.chart ok.2.1) P.pair hs.1).mp hit
  clear hit
  induction walk with
  | start => exact here _ _ _
  | step path edge on' ih =>
    exact ih.step (.inl ⟨Reduction.undirect edge,
      (Bool.eq_not_of_ne path.ends.2).trans (Bool.eq_not_of_ne on'.2).symm⟩) trivial

theorem Panel.mid_root (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (hs : P.live σ) (eq : mask (P.half σ) = mask c')
    (hq : ∀ η, Q.live η) (mu : u ∈ l) :
    (Q.frame u).root ↔ runHit G v x f (P.start σ) 4 u := by
  rw [Q.frame_root (hq (fun _ => false)) mu]
  have back : Reach (cut G v).edge c' (x r) u ↔
      Reach (cut G v).edge (P.half σ) (x r) u := by unfold Reach mono; rw [eq]
  rw [back]
  refine ⟨?_,P.hit_four_reach hs⟩
  intro path
  have s₀ := valid (pin := lanePin x l) P.proper σ
  rw [last_support (c := P.start σ) P.wheel P.finite s₀.1 (Twin.chart_of_same P.chart s₀.2.1) P.pair hs.1]
  have first : (Q.frame (x r)).a := ⟨fun _ => false,
    (Twin.chart_of_same Q.chart (valid (pin := lanePin x l) Q.proper (fun _ => false)).2.1).read r⟩
  have ne : mask (P.half σ) (x r) ≠ (f B).1 := by
    rw [eq]
    exact Q.frame_ad.mp (.inl first)
  have mr := (P.finite.2 _ _ (P.wheel.edge r)).1
  change Walk (cut G v).edge (fun w => w ∈ l ∧ mask (P.half σ) w ≠ (f B).1) (x r) u
  clear mu back
  induction path with
  | start => exact Walk.start ⟨mr,ne⟩
  | step path e _ ih =>
    have edge := e.elim (fun h => h.1) (fun h => (cut G v).symm h.1)
    exact ih.step (.inl edge) ⟨(P.finite.2 _ _ edge).2,fun h =>
      ih.ends.2 ((e.elim (fun t => t.2) (fun t => t.2.symm)).trans h)⟩

/-! 时间四的 AC 命中完全由下一张分组的 r 区决定，四种可能色逐一拉回。 -/

theorem previous_two {k j : Ink} {t : Prop} (step : Roles.Step k j t) :
    (k = A ↔ (j = A ∧ t) ∨ (j = D ∧ ¬t)) ∧
    (k = C ↔ (j = A ∧ ¬t) ∨ (j = D ∧ t)) := by
  unfold Roles.Step at step
  split at step
  · grind only
  · cases k <;> simp [Shadow.rev] at step <;> grind only

theorem Panel.four_read (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (dual : P.partner Q) (m : u ∈ l) :
    ((Q.frame u).prevA ↔ ∃ ξ : P.active Q, P.history ξ.val u 4 = A) ∧
    ((Q.frame u).prevC ↔ ∃ ξ : P.active Q, P.history ξ.val u 4 = C) ∧
    ((Q.frame u).c ↔ ∃ ξ : P.active Q, P.history ξ.val u 4 = B) ∧
    ((Q.frame u).b ↔ ∃ ξ : P.active Q, P.history ξ.val u 4 = D) := by
  have all := P.all_live_of_bad bad
  have choice (ξ : P.active Q) := previous_two (P.step_four (all ξ.val) m)
  have mid (ξ : P.active Q) := P.mid_root Q (all ξ.val) ξ.property (Q.all_live_of_bad bad) m
  have ma : (Q.frame u).a ↔ ∃ ξ : P.active Q, P.history ξ.val u 5 = A := P.mid_can (Q := Q) bad dual u _
  have md : (Q.frame u).d ↔ ∃ ξ : P.active Q, P.history ξ.val u 5 = D := P.mid_can (Q := Q) bad dual u _
  have mb : (Q.frame u).b ↔ ∃ ξ : P.active Q, P.history ξ.val u 5 = B := P.mid_can (Q := Q) bad dual u _
  have mc : (Q.frame u).c ↔ ∃ ξ : P.active Q, P.history ξ.val u 5 = C := P.mid_can (Q := Q) bad dual u _
  unfold Frame.prevA Frame.prevC
  rw [ma,md,mc,mb]
  refine ⟨?_,?_,exists_congr fun ξ => (P.open_time (all ξ.val) m 4 (by decide)).2,
    exists_congr fun ξ => (P.open_time (all ξ.val) m 4 (by decide)).1⟩
  · constructor
    · rintro (⟨⟨ξ,e⟩,h⟩|⟨⟨ξ,e⟩,h⟩)
      · exact ⟨ξ,(choice ξ).1.mpr (.inl ⟨e,(mid ξ).mp h⟩)⟩
      · exact ⟨ξ,(choice ξ).1.mpr (.inr ⟨e,mt (mid ξ).mpr h⟩)⟩
    rintro ⟨ξ,e⟩
    rcases (choice ξ).1.mp e with ⟨a,b⟩|⟨a,b⟩
    · exact .inl ⟨⟨ξ,a⟩,(mid ξ).mpr b⟩
    · exact .inr ⟨⟨ξ,a⟩,mt (mid ξ).mp b⟩
  constructor
  · rintro (⟨⟨ξ,e⟩,h⟩|⟨⟨ξ,e⟩,h⟩)
    · exact ⟨ξ,(choice ξ).2.mpr (.inl ⟨e,mt (mid ξ).mpr h⟩)⟩
    · exact ⟨ξ,(choice ξ).2.mpr (.inr ⟨e,(mid ξ).mp h⟩)⟩
  rintro ⟨ξ,e⟩
  rcases (choice ξ).2.mp e with ⟨a,b⟩|⟨a,b⟩
  · exact .inl ⟨⟨ξ,a⟩,mt (mid ξ).mp b⟩
  · exact .inr ⟨⟨ξ,a⟩,(mid ξ).mpr b⟩

end Xinghan.Joint
