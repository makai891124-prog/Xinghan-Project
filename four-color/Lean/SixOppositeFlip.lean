import SixPortal

/-!
# 一条对边的邻接可读出初始开关

对边 b→d 的两个端点在第五时刻分在两组。若 d 从 D 出发且 b 在第一时刻为 A，
则共同第三点 y 的第五时刻分组完全读出它在第零时刻的 B、C 方向。
翻转初始位若保住 b 的第一时刻读数，就不能两份都受阻。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (Time Stamp Edge Face stamp Across AcrossSix AcrossForm circuitSix)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e g h : V}
  {P : Setup G v x l f c} {σ : Bits G v x l c} {i : K G v x l c}
  {fs : List (Face V)}

open Xinghan.BitFiber
open Xinghan.Fixed (runHit)
variable {y : V} {τ : Bits G v x l c}

theorem Setup.opposite_middle (P : Setup G v x l f c) (hs : P.live σ)
    (bd : P.collar i b d) (b₁ : P.history σ b 1 = A) (d₀ : stamp (P.history σ d) 0)
    (bc : mask (P.half σ) b = (f B).1) (ad : mask (P.half σ) d ≠ (f B).1) :
    P.history σ b 2 = A ∧ runHit G v x f (P.start σ) 3 d := by
  have cb := P.collar_clock hs bd
  have cd := P.collar_clock hs (P.collar_symm bd)
  have b0 : ¬ stamp (P.history σ b) 0 := fun k => nomatch b₁.symm.trans ((cb 0).1.mpr k)
  have b1 : ¬ stamp (P.history σ b) 1 := fun k => nomatch b₁.symm.trans k
  have b2 : ¬ stamp (P.history σ b) 2 := by
    intro k
    have m := (P.mid_bit hs bd).mpr bc
    exact m.elim (cb.sparse 2 k).1 (cb.sparse 2 k).2
  have nd := mt (P.mid_bit hs (P.collar_symm bd)).mp ad
  obtain ⟨d3,d4⟩ := not_or.mp nd
  have old : P.history σ d 3 = A :=
    not_not.mp (mt (cd.notA 1).mpr (not_or.mpr ⟨(cd.sparse 0 d₀).1,
      not_or.mpr ⟨(cd.sparse 0 d₀).2,d3⟩⟩))
  refine ⟨not_not.mp (mt (cb.notA 0).mpr (not_or.mpr ⟨b0,not_or.mpr ⟨b1,b2⟩⟩)),?_⟩
  apply byContradiction
  intro no
  have next := P.step_three hs d
  rw [Roles.Step,ite_eq_right no,old] at next
  exact d4 next

theorem Setup.fifth_bc (P : Setup G v x l f c) (hs : P.live σ) (m : y ∈ l) :
    mask (P.half σ) y = (f B).1 ↔
      stamp (P.history σ y) 3 ∨ stamp (P.history σ y) 4 := by
  have marks := (P.open_time hs m).marks 3 (by decide)
  have c : stamp (P.history σ y) 3 ↔ P.half σ y = f C := by
    rw [← P.five_color_at hs m]
    exact marks.1.symm.trans ⟨congrArg f,fun h => P.chart.separate h⟩
  have b : stamp (P.history σ y) 4 ↔ P.half σ y = f B := by
    rw [← P.five_color_at hs m]
    exact marks.2.symm.trans ⟨congrArg f,fun h => P.chart.separate h⟩
  rw [c,b,or_comm]
  exact ⟨Fixed.two_in_one_bit _ _ _ (fun h => nomatch P.chart.separate h) P.pair,
    fun k => k.elim (congrArg Prod.fst) (fun h => (congrArg Prod.fst h).trans P.pair.symm)⟩

theorem Setup.third_reads (P : Setup G v x l f c) (hs : P.live σ)
    (own : P.owner y = some i) (yb : (cut G v).edge y b) (dy : (cut G v).edge d y)
    (b₁ : P.history σ b 1 = A) (b₂ : P.history σ b 2 = A)
    (d₃ : runHit G v x f (P.start σ) 3 d) :
    mask (P.half σ) y = (f B).1 ↔ P.start σ y = f C := by
  have m := (P.finite.2 _ _ yb).1
  have tape := P.open_time hs m
  have t0 := tape 0 (by decide)
  have t1 := tape 1 (by decide)
  have read : f (P.history σ y 0) = P.start σ y := P.history_ink hs 0 (by decide) _
  rw [P.fifth_bc hs m]
  rcases Fixed.two_in_one_bit (f B) (f C) (P.start σ y) (fun h => nomatch P.chart.separate h)
      P.pair (P.owner_tag own).1 with b0|c0
  · have z : P.history σ y 0 = B := P.chart.separate (read.trans b0)
    have y1 : P.history σ y 1 = C := t0.2.mpr z
    have y2 : stamp (P.history σ y) 2 := by
      have na : P.history σ y 2 ≠ A := fun k => P.hist_ne hs yb 2 (k.trans b₂.symm)
      have nb : P.history σ y 2 ≠ B := fun k => nomatch y1.symm.trans (t1.1.mp k)
      have nc : P.history σ y 2 ≠ C := fun k => nomatch y1.symm.trans (t1.2.mp k)
      unfold stamp
      cases e : P.history σ y 2 <;> simp_all only [ne_eq,not_true_eq_false]
    exact iff_of_false (not_or.mpr (tape.gap 2 (by decide) y2))
      (fun k => nomatch P.chart.separate (b0.symm.trans k))
  · have z : P.history σ y 0 = C := P.chart.separate (read.trans c0)
    have y1 : stamp (P.history σ y) 1 := by
      have na : P.history σ y 1 ≠ A := fun k => P.hist_ne hs yb 1 (k.trans b₁.symm)
      have nb : P.history σ y 1 ≠ B := fun k => nomatch z.symm.trans (t0.1.mp k)
      have nc : P.history σ y 1 ≠ C := fun k => nomatch z.symm.trans (t0.2.mp k)
      unfold stamp
      cases e : P.history σ y 1 <;> simp_all only [ne_eq,not_true_eq_false]
    have y3 : P.history σ y 3 = C := (tape.marks 1 (by decide)).1.mpr y1
    have hit := P.adj_hits hs 3 (by decide) dy (.inr y3) d₃
    have y4 : stamp (P.history σ y) 4 :=
      ((Roles.touched (P.step_three hs y) hit).resolve_left
        (fun h => nomatch y3.symm.trans h.1)).2
    exact iff_of_true (.inr y4) c0


/-- 单条对边已足够。在 b 处初次受阻状态不变就无法同时翻动第三点。 -/
theorem Setup.forbid_flip (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (bd : P.collar i b d)
    (s₁ : P.history σ b 1 = A) (t₁ : P.history (toggleAt i σ) b 1 = A)
    (d₀ : stamp (P.history σ d) 0)
    (bc : mask (P.half σ) b = (f B).1) (ad : mask (P.half σ) d ≠ (f B).1) : False := by
  obtain ⟨y,own,yb,dy⟩ := bd.2.2.2
  have diff : σ i ≠ toggleAt i σ i := by simp [toggleAt,ReturnOrder.set_at]
  have off : ∀ k, k ≠ i → σ k = toggleAt i σ k := fun k h => (ReturnOrder.set_off _ _ h).symm
  have src := P.single_source off diff
  have mi := P.bc_iff.mpr ⟨y,own⟩
  have eq : P.start σ d = P.start (toggleAt i σ) d :=
    byContradiction fun z => bd.2.1 (P.bc_member mi ((src d).mp z))
  have old := (P.initial_d ht).mpr (eq.symm.trans ((P.initial_d hs).mp d₀))
  have same := P.half_mask hs ht
  obtain ⟨s₂,s₃⟩ := P.opposite_middle hs bd s₁ d₀ bc ad
  obtain ⟨t₂,t₃⟩ := P.opposite_middle ht bd t₁ old (by rwa [← same]) (by rwa [← same])
  have source := P.third_reads hs own yb dy s₁ s₂ s₃
  have dest := P.third_reads ht own yb dy t₁ t₂ t₃
  rw [← same] at dest
  have test := source.symm.trans dest
  have ne := (src y).mpr ((tag_mem_iff i y).mp (P.owner_tag own).2)
  have values (z) : P.start z y = f B ∨ P.start z y = f C :=
    Fixed.two_in_one_bit _ _ _ (fun h => nomatch P.chart.separate h) P.pair (P.owner_tag own).1
  by_cases c₀ : P.start σ y = f C
  · exact ne (c₀.trans (test.mp c₀).symm)
  · exact ne (((values σ).resolve_right c₀).trans
      ((values _).resolve_right (mt test.mpr c₀)).symm)

theorem Setup.opposite6_flip (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (bd : P.collar i b d)
    (pattern : P.opposite6 σ a b d e g h)
    (fixed : P.history (toggleAt i σ) b 1 = A) : False := by
  obtain ⟨_,p,q,_⟩ := pattern
  have sw : P.history σ b 1 = A := by
    have no : ¬ Ten.recent (stamp (P.history σ b)) 9 := by
      unfold Ten.recent
      simp only [p]
      decide
    exact not_not.mp (mt ((P.collar_clock hs bd).notA 9).mpr no)
  have m := (P.finite.2 _ _ bd.2.2.1).2
  refine P.forbid_flip hs ht bd sw fixed ((q 0).mpr (.inl rfl)) ?_ ?_
  · exact (P.mid_bit hs bd).mp (.inl ((p 3).mpr (.inl rfl)))
  · rw [ne_eq,P.fifth_bc hs m,q,q]
    decide

/-- 异侧的非零六步闭走在翻动自己初始位后必有出口。 -/
theorem Setup.opposite6_dead (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (R : P.ring6 fs i a b d e g h) (nz : P.net fs σ i ≠ 0)
    (a₀ : stamp (P.history σ a) 0) (a₇ : ¬ stamp (P.history σ a) 7) :
    ¬ P.live (toggleAt i σ) := by
  intro ht
  obtain ⟨r,t,u,w,y,z,Q,p⟩ := P.opposite6_pattern hs surface R nz a₀ a₇
  obtain ⟨rt,tu,_⟩ := P.ring6_edges surface Q
  have fixed := P.opposite_b hs ht surface links Q p
  rcases p with p|p
  · exact P.opposite6_flip hs ht tu p fixed
  · exact P.opposite6_flip hs ht (P.collar_symm rt) p fixed

theorem Setup.opposite6_exit (P : Setup G v x l f c) (hs : P.live σ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (R : P.ring6 fs i a b d e g h) (nz : P.net fs σ i ≠ 0)
    (a₀ : stamp (P.history σ a) 0) (a₇ : ¬ stamp (P.history σ a) 7) :
    P.exitAt (toggleAt i σ) :=
  P.exit_of_dead (P.opposite6_dead hs surface links R nz a₀ a₇)

end Xinghan.Joint
