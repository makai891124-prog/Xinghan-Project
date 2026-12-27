import ThirteenColumns

/-!
# 任意一批五步连接上的逐面约束

每个索引对应一条实际连接，不能把相邻顶点分别满足的等式直接合取。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin laneSupport runHit Good back5 switchCube)
open Xinghan.Twin (K)
open Xinghan.Ten (border)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c} {u z w g h : V}
variable {c' : V → Color} {P : Panel G v x l f c} {Q : Panel G v x l f c'} {d₁ : V → Color}
variable {α : Type} {φ ψ : α → Bits G v x l c} {χ : α → Bits G v x l c'}


def Panel.batch (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (φ : α → Bits G v x l c) (χ : α → Bits G v x l c') :=
  ∀ i, P.half (φ i) = Q.start (χ i)

def Panel.lastPart (Q : Panel G v x l f c') (χ : α → Bits G v x l c') (a : V) : Frame :=
  (Q.frame a).tint (Q.part χ a)

theorem Frame.tint_root (m n : Frame) (hm : m.good) (hn : n.subset m) : (m.tint n).root ↔ m.root := by
  simp only [tint,root,ad,subset,good,bc] at *
  grind only

theorem Panel.batch_zero (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (φ : α → Bits G v x l c) (a : V) (k : Ink) :
    (∃ i, P.start (φ i) a = f k) ↔ ∃ i, P.history (φ i) a 0 = k := by
  apply exists_congr
  intro i
  have r : f (P.history (φ i) a 0) = P.start (φ i) a :=
    P.history_ink (P.all_live_of_bad bad _) 0 (by decide) a
  exact ⟨fun h => P.chart.separate (r.trans h),fun h => r.symm.trans (congrArg f h)⟩

theorem Panel.batch_four (P : Panel G v x l f c) [Nonempty α]
    (bad : ¬ DoubleUse G v) (go : P.batch Q φ χ) (m : u ∈ l) :
    ((Q.lastPart χ u).prevA ↔ ∃ i, P.history (φ i) u 4 = A) ∧
    ((Q.lastPart χ u).prevC ↔ ∃ i, P.history (φ i) u 4 = C) ∧
    ((Q.lastPart χ u).c ↔ ∃ i, P.history (φ i) u 4 = B) ∧
    ((Q.lastPart χ u).b ↔ ∃ i, P.history (φ i) u 4 = D) := by
  have all := P.all_live_of_bad bad
  have choice (i) := previous_two (P.step_four (all (φ i)) m)
  have mid (i) : (Q.lastPart χ u).root ↔ runHit G v x f (P.start (φ i)) 4 u :=
    (Frame.tint_root _ _ (Q.frame_good u) (Q.part_sub χ u)).trans (P.mid_root Q (all (φ i))
      ((congrArg mask (go i)).trans (valid (pin := lanePin x l) Q.proper (χ i)).2.2)
      (Q.all_live_of_bad bad) m)
  have five (k : Ink) : (∃ i, Q.start (χ i) u = f k) ↔ ∃ i, P.history (φ i) u 5 = k := by
    apply exists_congr
    intro i
    have r : f (P.history (φ i) u 5) = Q.start (χ i) u :=
      (P.read_five (all (φ i))).trans (congrFun (go i) u)
    exact ⟨fun h => P.chart.separate (r.trans h),fun h => r.symm.trans (congrArg f h)⟩
  have ma : (Q.lastPart χ u).a ↔ ∃ i, P.history (φ i) u 5 = A := five A
  have md : (Q.lastPart χ u).d ↔ ∃ i, P.history (φ i) u 5 = D := five D
  have mb : (Q.lastPart χ u).b ↔ ∃ i, P.history (φ i) u 5 = B := five B
  have mc : (Q.lastPart χ u).c ↔ ∃ i, P.history (φ i) u 5 = C := five C
  unfold Frame.prevA Frame.prevC
  rw [ma,md,mc,mb]
  refine ⟨?_,?_,exists_congr fun ξ => (P.open_time (all (φ ξ)) m 4 (by decide)).2,
    exists_congr fun ξ => (P.open_time (all (φ ξ)) m 4 (by decide)).1⟩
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

theorem Panel.batch_early (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (φ : α → Bits G v x l c) (a : V) :
    ((P.part φ a).ac ↔ ∃ ξ : α, earlySide (P.history (φ ξ) a 0)) ∧
    ((P.part φ a).bd ↔ ∃ ξ : α, ¬earlySide (P.history (φ ξ) a 0)) ∧
    ((P.part φ a).d ↔ ∃ ξ : α, P.history (φ ξ) a 0 = D) ∧
    ((P.part φ a).nonD ↔ ∃ ξ : α, P.history (φ ξ) a 0 ≠ D) := by
  have last (k : Ink) : k ≠ D ↔ (k = A ∨ k = C) ∨ k = B := by cases k <;> simp
  simp only [early_other]
  simp only [Frame.nonD,Frame.ac,Frame.bd,Panel.part,P.batch_zero bad φ,and_true,
    earlySide,last,exists_or]

theorem Panel.batch_late (P : Panel G v x l f c) [Nonempty α] (bad : ¬ DoubleUse G v)
    (go : P.batch Q φ χ) (m : a ∈ l) :
    ((Q.lastPart χ a).prevBC ↔ ∃ ξ : α, lateSide (P.history (φ ξ) a 4)) ∧
    ((Q.lastPart χ a).prevAD ↔ ∃ ξ : α, ¬lateSide (P.history (φ ξ) a 4)) ∧
    ((Q.lastPart χ a).prevC ↔ ∃ ξ : α, P.history (φ ξ) a 4 = C) ∧
    ((Q.lastPart χ a).prevNonC ↔ ∃ ξ : α, P.history (φ ξ) a 4 ≠ C) := by
  obtain ⟨va,vc,vb,vd⟩ := P.batch_four (Q := Q) bad go m
  have last (k : Ink) : k ≠ C ↔ k = A ∨ k = D ∨ k = B := by cases k <;> simp
  simp only [late_other]
  simp only [Frame.prevBC,Frame.prevAD,Frame.prevNonC,Frame.bc,va,vc,vb,vd,
    lateSide,last,exists_or]
  grind only

theorem Panel.batch_exclude (P : Panel G v x l f c) [Nonempty α] (bad : ¬ DoubleUse G v)
    (go : P.batch Q φ χ) (e : (cut G v).edge a b) :
    Frame.exclude (P.part φ a) (Q.lastPart χ a) (P.part φ b) (Q.lastPart χ b) := by
  obtain ⟨ma,mb⟩ := P.finite.2 _ _ e
  obtain ⟨x₁,x₂,_⟩ := P.batch_early bad φ a
  obtain ⟨y₁,y₂,_⟩ := P.batch_early bad φ b
  obtain ⟨u₁,u₂,_⟩ := P.batch_late (Q := Q) bad go ma
  obtain ⟨v₁,v₂,_⟩ := P.batch_late (Q := Q) bad go mb
  rw [Frame.exclude,x₁,x₂,y₁,y₂,u₁,u₂,v₁,v₂]
  have all := P.all_live_of_bad bad
  constructor
  · apply transfer_exclusion (S := α)
    exact fun ξ x y p q => P.hist_ne (all (φ ξ)) e 1
      ((early_late_one (P.open_time (all (φ ξ)) ma) x y).trans
        (early_late_one (P.open_time (all (φ ξ)) mb) p q).symm)
  have no (ξ : α) (x : ¬earlySide (P.history (φ ξ) a 0)) (y : ¬lateSide (P.history (φ ξ) a 4))
      (p : ¬earlySide (P.history (φ ξ) b 0)) (q : ¬lateSide (P.history (φ ξ) b 4)) : False :=
    P.hist_ne (all (φ ξ)) e 3 ((early_late_three (P.open_time (all (φ ξ)) ma) x y).trans
      (early_late_three (P.open_time (all (φ ξ)) mb) p q).symm)
  simpa only [not_not] using transfer_exclusion no

theorem Panel.batch_disjoint (P : Panel G v x l f c) [Nonempty α] (bad : ¬ DoubleUse G v)
    (go : P.batch Q φ χ) (m : a ∈ l) :
    Frame.disjoint (P.part φ a) (Q.lastPart χ a) := by
  obtain ⟨_,_,x₁,x₂⟩ := P.batch_early bad φ a
  obtain ⟨_,_,u₁,u₂⟩ := P.batch_late (Q := Q) bad go m
  rw [Frame.disjoint,x₁,x₂,u₁,u₂]
  have no (ξ : α) (h : P.history (φ ξ) a 0 = D) (q : P.history (φ ξ) a 4 = C) : False := by
    have o := P.open_time (P.all_live_of_bad bad (φ ξ)) m
    exact nomatch ((first_pair o).mpr h).symm.trans ((second_pair o).mp q)
  exact ⟨fun ⟨ξ,h⟩ => ⟨ξ,no ξ h⟩,fun ⟨ξ,hc⟩ => ⟨ξ,fun h => no ξ h hc⟩⟩

theorem Panel.batch_witness (P : Panel G v x l f c) [Nonempty α] (bad : ¬ DoubleUse G v)
    (go : P.batch Q φ χ)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    ¬(P.part φ a).d → ¬(Q.lastPart χ a).prevC →
    ¬(P.part φ b).d → ¬(Q.lastPart χ b).prevC →
    ((P.part φ d).nonD → (Q.lastPart χ d).prevC) ∧
    ((Q.lastPart χ d).prevNonC → (P.part φ d).d) := by
  have all := P.all_live_of_bad bad
  obtain ⟨ma,mb⟩ := P.finite.2 _ _ ab
  have md := (P.finite.2 _ _ bd).2
  intro a₁ a₂ b₁ b₂
  have missing {u : V} (mu : u ∈ l) (k : ¬ (P.part φ u).d) (g : ¬ (Q.lastPart χ u).prevC)
      (ξ : α) : ¬ (P.history (φ ξ) u 2 = C ∨ P.history (φ ξ) u 2 = D) := by
    have o := P.open_time (all (φ ξ)) mu
    exact fun h => h.elim
      (fun r => k ((P.batch_zero bad φ _ D).mpr ⟨ξ,(first_pair o).mp r⟩))
      (fun r => g ((P.batch_four (Q := Q) bad go mu).2.1.mpr ⟨ξ,(second_pair o).mpr r⟩))
  have either (ξ : α) : P.history (φ ξ) d 0 = D ∨ P.history (φ ξ) d 4 = C :=
    (triangle_middle (P.hist_ne (all (φ ξ)) ab 2) (P.hist_ne (all (φ ξ)) bd 2) (P.hist_ne (all (φ ξ)) da 2)
      (missing ma a₁ a₂ ξ) (missing mb b₁ b₂ ξ)).imp
        (first_pair (P.open_time (all (φ ξ)) md)).mp (second_pair (P.open_time (all (φ ξ)) md)).mpr
  obtain ⟨_,_,t,k⟩ := P.batch_early bad φ d
  obtain ⟨_,_,r,m⟩ := P.batch_late (Q := Q) bad go md
  constructor
  · intro h
    obtain ⟨ξ,ne⟩ := k.mp h
    exact r.mpr ⟨ξ,(either ξ).resolve_left ne⟩
  intro h
  obtain ⟨ξ,ne⟩ := m.mp h
  exact t.mpr ⟨ξ,(either ξ).resolve_right ne⟩


end Xinghan.Joint
