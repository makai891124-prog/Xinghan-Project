import ThirteenPartner

/-! 单条边上的时间传递。转移规律只用到第 0 至 4 时刻。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Twin (K)
open Xinghan.Ten (Time)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {i j : K G v x l c} {u w y g h : V} {c' : V → Color}
variable {P : Panel G v x l f c} {Q : Panel G v x l f c'}

def earlySide (i : Ink) := i = A ∨ i = C
def lateSide (i : Ink) := i = B ∨ i = C

theorem early_other {i : Ink} : ¬earlySide i ↔ i = B ∨ i = D := by
  cases i <;> simp [earlySide]

theorem late_other {i : Ink} : ¬lateSide i ↔ i = A ∨ i = D := by
  cases i <;> simp [lateSide]

theorem first_pair {w : Time → Ink} (hw : OpenTime w) :
    w 2 = C ↔ w 0 = D := (hw.marks 0 (by decide)).1

theorem second_pair {w : Time → Ink} (hw : OpenTime w) :
    w 4 = C ↔ w 2 = D := (hw.marks 2 (by decide)).1

theorem early_late_one {w : Time → Ink} (hw : OpenTime w)
    (start : earlySide (w 0)) (last : lateSide (w 4)) : w 1 = A := by
  have d : w 1 ≠ D := by
    intro t
    have next : w 4 = B ∨ w 4 = C := last
    exact next.elim (fun b => (hw.gap 1 (by decide) t).2
      (((hw.marks 2 (by decide)).2).mp b))
      (fun c => (hw.gap 1 (by decide) t).1 ((second_pair hw).mp c))
  have r : w 1 = B ↔ w 0 = D := (hw 0 (by decide)).1
  have s : w 1 = C ↔ w 0 = B := (hw 0 (by decide)).2
  unfold earlySide at start
  cases e : w 1 <;> grind only

theorem early_late_three {w : Time → Ink} (hw : OpenTime w)
    (start : ¬earlySide (w 0)) (last : ¬lateSide (w 4)) : w 3 = A := by
  have d : w 3 ≠ D := fun k => last (.inl ((hw.marks 2 (by decide)).2.mpr k))
  have b : w 3 ≠ B := fun k => last (.inr ((second_pair hw).mpr ((hw 2 (by decide)).1.mp k)))
  have c : w 3 ≠ C := by
    intro k
    have d₁ : w 1 = D := (hw.marks 1 (by decide)).1.mp k
    rcases early_other.mp start with f|f
    · exact nomatch ((hw 0 (by decide)).2.mpr f).symm.trans d₁
    · exact nomatch ((hw 0 (by decide)).1.mpr f).symm.trans d₁
  cases e : w 3 <;> grind only

theorem Panel.frame_early (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (dual : P.partner Q) (a : V) :
    ((P.frame a).ac ↔ ∃ ξ : P.active Q, earlySide (P.history ξ.val a 0)) ∧
    ((P.frame a).bd ↔ ∃ ξ : P.active Q, ¬earlySide (P.history ξ.val a 0)) ∧
    ((P.frame a).d ↔ ∃ ξ : P.active Q, P.history ξ.val a 0 = D) ∧
    ((P.frame a).nonD ↔ ∃ ξ : P.active Q, P.history ξ.val a 0 ≠ D) := by
  have last (k : Ink) : k ≠ D ↔ (k = A ∨ k = C) ∨ k = B := by cases k <;> simp
  simp only [early_other]
  simp only [Frame.nonD,Frame.ac,Frame.bd,Panel.frame,P.zero_can (Q := Q) bad dual,and_true,
    earlySide,last,exists_or]

theorem Panel.frame_late (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (dual : P.partner Q) (m : a ∈ l) :
    ((Q.frame a).prevBC ↔ ∃ ξ : P.active Q, lateSide (P.history ξ.val a 4)) ∧
    ((Q.frame a).prevAD ↔ ∃ ξ : P.active Q, ¬lateSide (P.history ξ.val a 4)) ∧
    ((Q.frame a).prevC ↔ ∃ ξ : P.active Q, P.history ξ.val a 4 = C) ∧
    ((Q.frame a).prevNonC ↔ ∃ ξ : P.active Q, P.history ξ.val a 4 ≠ C) := by
  obtain ⟨va,vc,vb,vd⟩ := P.four_read (Q := Q) bad dual m
  have last (k : Ink) : k ≠ C ↔ k = A ∨ k = D ∨ k = B := by cases k <;> simp
  simp only [late_other]
  simp only [Frame.prevBC,Frame.prevAD,Frame.prevNonC,Frame.bc,va,vc,vb,vd,
    lateSide,last,exists_or]
  grind only

theorem transfer_exclusion {S : Type} {p q t r : S → Prop}
    (no : ∀ x, p x → q x → t x → r x → False)
    (a : ¬ ∃ x, ¬ p x) (b : ¬ ∃ x, ¬ q x) :
    ((∃ x, t x) → ∃ x, ¬ r x) ∧ ((∃ x, r x) → ∃ x, ¬ t x) := by
  have h (x) := no x (not_not.mp fun e => a ⟨x,e⟩) (not_not.mp fun e => b ⟨x,e⟩)
  exact ⟨fun ⟨x,k⟩ => ⟨x,h x k⟩,fun ⟨x,k⟩ => ⟨x,fun l => h x l k⟩⟩

theorem Panel.frame_exclude (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (dual : P.partner Q) (e : (cut G v).edge a b) :
    Frame.exclude (P.frame a) (Q.frame a) (P.frame b) (Q.frame b) := by
  obtain ⟨ma,mb⟩ := P.finite.2 _ _ e
  obtain ⟨x₁,x₂,_⟩ := P.frame_early (Q := Q) bad dual a
  obtain ⟨y₁,y₂,_⟩ := P.frame_early (Q := Q) bad dual b
  obtain ⟨u₁,u₂,_⟩ := P.frame_late (Q := Q) bad dual ma
  obtain ⟨v₁,v₂,_⟩ := P.frame_late (Q := Q) bad dual mb
  rw [Frame.exclude,x₁,x₂,y₁,y₂,u₁,u₂,v₁,v₂]
  have all := P.all_live_of_bad bad
  constructor
  · apply transfer_exclusion (S := P.active Q)
    exact fun ξ x y p q => P.hist_ne (all ξ.val) e 1
      ((early_late_one (P.open_time (all ξ.val) ma) x y).trans
        (early_late_one (P.open_time (all ξ.val) mb) p q).symm)
  have no (ξ : P.active Q) (x : ¬earlySide (P.history ξ.val a 0)) (y : ¬lateSide (P.history ξ.val a 4))
      (p : ¬earlySide (P.history ξ.val b 0)) (q : ¬lateSide (P.history ξ.val b 4)) : False :=
    P.hist_ne (all ξ.val) e 3 ((early_late_three (P.open_time (all ξ.val) ma) x y).trans
      (early_late_three (P.open_time (all ξ.val) mb) p q).symm)
  simpa only [not_not] using transfer_exclusion no

theorem Panel.frame_disjoint (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (dual : P.partner Q) (m : a ∈ l) :
    Frame.disjoint (P.frame a) (Q.frame a) := by
  obtain ⟨_,_,x₁,x₂⟩ := P.frame_early (Q := Q) bad dual a
  obtain ⟨_,_,u₁,u₂⟩ := P.frame_late (Q := Q) bad dual m
  rw [Frame.disjoint,x₁,x₂,u₁,u₂]
  have no (ξ : P.active Q) (h : P.history ξ.val a 0 = D) (q : P.history ξ.val a 4 = C) : False := by
    have o := P.open_time (P.all_live_of_bad bad ξ.val) m
    exact nomatch ((first_pair o).mpr h).symm.trans ((second_pair o).mp q)
  exact ⟨fun ⟨ξ,h⟩ => ⟨ξ,no ξ h⟩,fun ⟨ξ,hc⟩ => ⟨ξ,fun h => no ξ h hc⟩⟩

/-! 三角面中至少有一个点读到 D₀ 或 C₄。两块交换次序后仍成立。 -/

def Panel.see (P : Panel G v x l f c) (Q : Panel G v x l f c') (a : V) : ViewPair :=
  ⟨P.frame a,Q.frame a⟩

theorem triangle_middle {i j k : Ink} (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (ni : ¬ (i = C ∨ i = D)) (nj : ¬ (j = C ∨ j = D)) : k = C ∨ k = D := by
  have ab {t : Ink} (n : ¬ (t = C ∨ t = D)) : t = A ∨ t = B := by
    cases t <;> grind only
  exact byContradiction fun h => by
    have r := ab ni
    have s := ab nj
    have t := ab h
    grind only

theorem Panel.view_witness (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (dual : P.partner Q)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    (P.see Q a).witness (P.see Q b) (P.see Q d) := by
  have all := P.all_live_of_bad bad
  obtain ⟨ma,mb⟩ := P.finite.2 _ _ ab
  have md := (P.finite.2 _ _ bd).2
  intro a₁ a₂ b₁ b₂
  have missing {u : V} (mu : u ∈ l) (k : ¬ (P.frame u).d) (g : ¬ (Q.frame u).prevC)
      (ξ : P.active Q) : ¬ (P.history ξ.val u 2 = C ∨ P.history ξ.val u 2 = D) := by
    have o := P.open_time (all ξ.val) mu
    exact fun h => h.elim
      (fun r => k ((P.zero_can (Q := Q) bad dual _ D).mpr ⟨ξ,(first_pair o).mp r⟩))
      (fun r => g ((P.four_read (Q := Q) bad dual mu).2.1.mpr ⟨ξ,(second_pair o).mpr r⟩))
  have either (ξ : P.active Q) : P.history ξ.val d 0 = D ∨ P.history ξ.val d 4 = C :=
    (triangle_middle (P.hist_ne (all ξ.val) ab 2) (P.hist_ne (all ξ.val) bd 2) (P.hist_ne (all ξ.val) da 2)
      (missing ma a₁ a₂ ξ) (missing mb b₁ b₂ ξ)).imp
        (first_pair (P.open_time (all ξ.val) md)).mp (second_pair (P.open_time (all ξ.val) md)).mpr
  obtain ⟨_,_,t,k⟩ := P.frame_early (Q := Q) bad dual d
  obtain ⟨_,_,r,m⟩ := P.frame_late (Q := Q) bad dual md
  constructor
  · intro h
    obtain ⟨ξ,ne⟩ := k.mp h
    exact r.mpr ⟨ξ,(either ξ).resolve_left ne⟩
  intro h
  obtain ⟨ξ,ne⟩ := m.mp h
  exact t.mpr ⟨ξ,(either ξ).resolve_right ne⟩

theorem Panel.view_next (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (dual : P.partner Q) (ab : (cut G v).edge a b) :
    (P.see Q a).next (P.see Q b) :=
  ⟨P.frame_link ab,Q.frame_link ab,P.frame_exclude (Q := Q) bad dual ab,
    Q.frame_exclude (Q := P) bad (P.partner_rev (Q := Q) dual) ab⟩

theorem Panel.view_step (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (dual : P.partner Q)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    (P.see Q a).step (P.see Q b) (P.see Q d) := by
  have ma := (P.finite.2 _ _ ab).1
  have rev := P.partner_rev (Q := Q) dual
  exact ⟨⟨P.frame_good a,Q.frame_good a,P.frame_disjoint (Q := Q) bad dual ma,
    Q.frame_disjoint (Q := P) bad rev ma⟩,P.view_next (Q := Q) bad dual ab,
    P.view_next (Q := Q) bad dual ((cut G v).symm ab),
    P.view_witness (Q := Q) bad dual ab bd da,Q.view_witness (Q := P) bad rev ab bd da⟩

theorem Panel.view_triangle (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (dual : P.partner Q)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    (P.see Q a).triangle (P.see Q b) (P.see Q d) :=
  ⟨P.view_step (Q := Q) bad dual ab bd da,P.view_step (Q := Q) bad dual bd da ab,
    P.view_step (Q := Q) bad dual da ab bd,P.frame_mixed ab bd da,Q.frame_mixed ab bd da⟩

end Xinghan.Joint
