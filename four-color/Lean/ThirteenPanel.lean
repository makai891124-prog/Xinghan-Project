import ThirteenBasis
import ThirteenFrame

/-!
# 任意一张第一位图样

保留五边界，不限制同一边界还有几张图样。以下回返只需逐轮受阻，
不预设第五步或第十步回到任何指定图样。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse Supports)
open Xinghan.Shadow (Seat Ink Chart)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk Link Two)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin Wheel Good Stuck5 back5)
open Xinghan.Twin (K)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c}
variable {u z w y g h : V} {c' : V → Color}

structure Panel (G : Graph V) (v : V) (x : Seat → V) (l : List V)
    (f : Ink → Color) (c : V → Color) : Prop where
  wheel : Wheel G v x
  finite : Supports (cut G v) l
  proper : Good G v c
  chart : Chart (c ∘ x) p f
  pair : (f B).1 = (f C).1

theorem Setup.panel (P : Setup G v x l f c) : Panel G v x l f c :=
  ⟨P.wheel,P.finite,P.proper,P.chart,P.pair⟩

variable {P : Panel G v x l f c} {Q : Panel G v x l f c'}

noncomputable def Panel.start (_ : Panel G v x l f c) (σ : Bits G v x l c) :=
  realize (cut G v).edge (lanePin x l) c σ

noncomputable def Panel.half (P : Panel G v x l f c) (σ : Bits G v x l c) :=
  back5 G v x f (P.start σ) l

noncomputable def Panel.history (P : Panel G v x l f c) (σ : Bits G v x l c) :=
  Ten.tape G v x f (P.start σ) (P.half σ)

def Panel.live (P : Panel G v x l f c) (σ : Bits G v x l c) : Prop :=
  Stuck5 G v x f (P.start σ) ∧ Stuck5 G v x f (P.half σ)

theorem Panel.stuck (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    {d : V → Color} (ok : Good G v d) (eq : Same (lanePin x l) c d) :
    Stuck5 G v x f d := by
  apply byContradiction
  intro h
  obtain ⟨_,e⟩ := Twin.first_exit h
  exact bad (Twin.first_wins P.wheel ok (Twin.chart_of_same P.chart eq) e)

theorem Panel.all_live_of_bad (P : Panel G v x l f c) (bad : ¬ DoubleUse G v)
    (σ : Bits G v x l c) : P.live σ := by
  have z := valid (pin := lanePin x l) P.proper σ
  have live := P.stuck bad z.1 z.2.1
  obtain ⟨ok,eq⟩ := Fixed.back5_valid P.wheel P.finite z.1
    (Twin.chart_of_same P.chart z.2.1) live
  exact ⟨live,P.stuck bad ok fun u h => (eq u h).trans (z.2.1 u h)⟩

theorem Panel.half_valid (P : Panel G v x l f c) (hs : P.live σ) :
    Good G v (P.half σ) ∧ Same (lanePin x l) c (P.half σ) := by
  have z := valid (pin := lanePin x l) P.proper σ
  obtain ⟨ok,eq⟩ := Fixed.back5_valid P.wheel P.finite z.1 (Twin.chart_of_same P.chart z.2.1) hs.1
  exact ⟨ok,fun u h => (eq u h).trans (z.2.1 u h)⟩

theorem Panel.flip_at_tag (P : Panel G v x l f c) (σ : Bits G v x l c)
    (j : K G v x l c) (u : V) :
    P.start σ u ≠ P.start (toggleAt j σ) u ↔
      tag (cut G v).edge (lanePin x l) c u = some j := by
  cases k : tag (cut G v).edge (lanePin x l) c u with
  | none => simp [start,realize,k,BitFiber.read]
  | some a =>
    by_cases eq : a = j
    · subst a
      simp [start,realize,k,BitFiber.read,change,toggleAt,ReturnOrder.set_at]
    simp [start,realize,k,BitFiber.read,toggleAt,ReturnOrder.set_off _ _ eq,eq]

theorem Panel.ad_two (P : Panel G v x l f c) (ad : mask c u ≠ (f B).1)
    (τ : Bits G v x l c) : P.start τ u = f A ∨ P.start τ u = f D := by
  obtain ⟨j,h⟩ := Fixed.named P.chart (P.start τ u)
  cases j with
  | A => exact .inl h.symm
  | B => exact (ad (congrArg Prod.fst h.symm : (P.start τ u).1 = (f B).1)).elim
  | C => exact (ad ((congrArg Prod.fst h.symm).trans P.pair.symm)).elim
  | D => exact .inr h.symm

theorem Panel.ad_swap (P : Panel G v x l f c) (ad : mask c u ≠ (f B).1)
    (mark : tag (cut G v).edge (lanePin x l) c u = some j) (τ : Bits G v x l c) :
    (P.start τ u = f A ∧ P.start (toggleAt j τ) u = f D) ∨
      (P.start τ u = f D ∧ P.start (toggleAt j τ) u = f A) := by
  have ne := ((P.flip_at_tag τ j u).mpr mark).symm
  rcases P.ad_two ad τ with a|d <;> rcases P.ad_two ad (toggleAt j τ) with aa|dd
  · exact (ne (aa.trans a.symm)).elim
  · exact .inl ⟨a,dd⟩
  · exact .inr ⟨d,aa⟩
  · exact (ne (dd.trans d.symm)).elim

/-! 区分 r 一侧。固定 AD 点若在这一侧，所属的同组分量只能接到 r。 -/

def Panel.passable (_P : Panel G v x l f c) (u : V) :=
  mask c u ≠ (f B).1 ∨ tag (cut G v).edge (lanePin x l) c u ≠ none

theorem Panel.locked_bc_path_of_five (P : Panel G v x l f c) (hs : Fixed.Stuck5 G v x f (P.start σ)) :
    Walk (cut G v).edge (fun u => ¬ P.passable u) (x q) (x s) := by
  have way : Link (cut G v).edge (P.start σ) (P.start σ (x q)) (P.start σ (x s))
      (x q) (x s) := (hs 0 (by decide)).1
  have ch := Twin.chart_of_same P.chart (valid (pin := lanePin x l) P.proper σ).2.1
  rw [show P.start σ (x q) = f B from ch.read q,
    show P.start σ (x s) = f C from ch.read s] at way
  have bit {j} (h : Kempe.Two (P.start σ) (f B) (f C) j) : mask c j = (f B).1 :=
    (congrFun (valid (pin := lanePin x l) P.proper σ).2.2 j).symm.trans
      (h.elim (fun e => congrArg Prod.fst e) (fun e => (congrArg Prod.fst e).trans P.pair.symm))
  have path {j} (h : Link (cut G v).edge (P.start σ) (f B) (f C) (x q) j) :
      Reach (cut G v).edge c (x q) j := by
    induction h with
    | start => exact here _ _ _
    | step path e m ih =>
      exact ih.step (.inl ⟨Reduction.undirect e,(bit path.ends).trans (bit m).symm⟩) trivial
  apply Fixed.stay_inside way
  intro j t
  have fix : tag (cut G v).edge (lanePin x l) c (x q) = none :=
    tag_pin _ _ (.inr ⟨q,rfl⟩)
  exact not_or.mpr ⟨not_not.mpr (bit t.ends),not_not.mpr ((tag_eq _ (path t)).symm.trans fix)⟩

theorem Panel.locked_bc_path (P : Panel G v x l f c) (hs : P.live σ) :
    Walk (cut G v).edge (fun u => ¬ P.passable u) (x q) (x s) :=
  P.locked_bc_path_of_five hs.1

theorem Panel.rim_barrier_of_five (P : Panel G v x l f c) (hs : Fixed.Stuck5 G v x f (P.start σ)) :
    ¬ Walk (cut G v).edge P.passable (x r) (x t) := by
  intro bad
  have a := P.wheel
  have nd : [x p,x q,x r,x s,x t].Nodup := a.rim.1
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  obtain ⟨⟨_,pr,ps,_⟩,⟨_,qs,qt⟩,⟨_,rt⟩,_⟩ := nd
  exact (Reduction.five_noncrossing_both a.planar (a.spoke p) (a.spoke q) (a.spoke r)
    (a.spoke s) (a.spoke t) (a.ring p) (a.ring q) (a.ring r) (a.ring s) (a.ring t)
    pr ps qs qt rt).2 ⟨_,_,P.locked_bc_path_of_five hs,bad,fun _ m => m⟩

theorem Panel.rim_barrier (P : Panel G v x l f c) (hs : P.live σ) :
    ¬ Walk (cut G v).edge P.passable (x r) (x t) :=
  P.rim_barrier_of_five hs.1

theorem Panel.pass_reach (P : Panel G v x l f c) (m : P.passable a)
    (way : Reach (cut G v).edge c a b) : Walk (cut G v).edge P.passable a b := by
  induction way with
  | start => exact .start m
  | @step y z path e _ ih =>
    have yz : (cut G v).edge y z := e.elim (fun h => h.1) (fun h => (cut G v).symm h.1)
    apply ih.step (.inl yz)
    have h := path.step e trivial
    unfold Panel.passable
    rw [← mask_along h,← tag_eq (lanePin x l) h]
    exact m

def Panel.rSide (P : Panel G v x l f c) (u : V) :=
  Walk (cut G v).edge P.passable (x r) u

theorem Panel.region_same (P : Panel G v x l f c)
    (h : Walk (cut G v).edge P.passable u w) : P.rSide u ↔ P.rSide w :=
  ⟨fun k => Walk.append k h,fun k => Walk.append k (Reduction.reverse_walk h)⟩

theorem Panel.pinned_to_r_of_five (P : Panel G v x l f c) (hs : Fixed.Stuck5 G v x f (P.start σ))
    (ad : mask c u ≠ (f B).1) (m : u ∈ l)
    (pin : tag (cut G v).edge (lanePin x l) c u = none) (hu : P.rSide u) :
    Reach (cut G v).edge c (x r) u := by
  have free : ¬ Free (cut G v).edge (lanePin x l) c u := by
    intro h
    simp [tag,h] at pin
  unfold Free at free
  obtain ⟨d,h⟩ := not_forall.mp free
  obtain ⟨path,pin⟩ := Classical.not_imp.mp h
  have mem : d ∈ l := by
    induction path with
    | start => exact m
    | step _ e _ _ =>
      exact e.elim (fun a => (P.finite.2 _ _ a.1).2) (fun a => (P.finite.2 _ _ a.1).1)
  obtain ⟨j,rfl⟩ := (not_not.mp pin).resolve_left (not_not.mpr mem)
  have outside : mask c (x j) ≠ (f B).1 := fun e => ad ((mask_along path).trans e)
  have reach := Walk.append hu (P.pass_reach (.inl ad) path)
  cases j with
  | p =>
    have tt : (cut G v).edge (x t) (x p) := P.wheel.edge t
    have adt : mask c (x t) ≠ (f B).1 := by
      intro e
      have m := (congrArg Prod.fst (P.chart.read t)).symm.trans e
      rcases Fixed.two_in_one_bit (f B) (f C) (f D) (fun e => nomatch P.chart.separate e)
        P.pair m with e|e <;> exact nomatch P.chart.separate e
    exact (P.rim_barrier_of_five hs (reach.step (.inr tt) (.inl adt))).elim
  | q => exact (outside (congrArg Prod.fst (P.chart.read q))).elim
  | s => exact (outside ((congrArg Prod.fst (P.chart.read s)).trans P.pair.symm)).elim
  | t => exact (P.rim_barrier_of_five hs reach).elim
  | r => exact Reduction.reverse_walk path

theorem Panel.pinned_to_r (P : Panel G v x l f c) (hs : P.live σ)
    (ad : mask c u ≠ (f B).1) (m : u ∈ l)
    (pin : tag (cut G v).edge (lanePin x l) c u = none) (hu : P.rSide u) :
    Reach (cut G v).edge c (x r) u :=
  P.pinned_to_r_of_five hs.1 ad m pin hu

/-! 每个谓词都量化同一整块的实际起点。按同组边传递时保留见证起点。 -/

def Panel.can (P : Panel G v x l f c) (a : V) (k : Ink) :=
  ∃ ξ, P.start ξ a = f k

def Panel.frame (P : Panel G v x l f c) (u : V) : Frame :=
  ⟨P.can u A,P.can u B,P.can u C,P.can u D,P.rSide u⟩

theorem Panel.bc_two (P : Panel G v x l f c) (eq : mask c u = (f B).1)
    (σ : Bits G v x l c) : P.start σ u = f B ∨ P.start σ u = f C :=
  Fixed.two_in_one_bit _ _ _ (fun h => nomatch P.chart.separate h) P.pair
    ((congrFun (valid (pin := lanePin x l) P.proper σ).2.2 u).trans eq)

theorem Panel.frame_bc (P : Panel G v x l f c) :
    (P.frame u).bc ↔ mask c u = (f B).1 := by
  constructor
  · rintro (⟨ξ,e⟩|⟨ξ,e⟩)
    · exact (congrArg Prod.fst e : (P.start ξ u).1 = (f B).1)
    · exact (congrArg Prod.fst e).trans P.pair.symm
  · intro eq
    let σ : Bits G v x l c := fun _ => false
    exact (P.bc_two eq σ).imp (fun e => ⟨σ,e⟩) (fun e => ⟨σ,e⟩)

theorem Panel.frame_ad (P : Panel G v x l f c) :
    (P.frame u).ad ↔ mask c u ≠ (f B).1 := by
  constructor
  · rintro (⟨ξ,e⟩|⟨ξ,e⟩) k <;> rcases P.bc_two k ξ with t|t <;>
      exact nomatch P.chart.separate (e.symm.trans t)
  · intro ne
    let σ : Bits G v x l c := fun _ => false
    exact (P.ad_two ne σ).imp (fun e => ⟨σ,e⟩) (fun e => ⟨σ,e⟩)

theorem Panel.frame_good (P : Panel G v x l f c) (a : V) : (P.frame a).good :=
  P.frame_ad.trans (not_congr P.frame_bc.symm)

theorem Panel.frame_free (P : Panel G v x l f c) :
    tag (cut G v).edge (lanePin x l) c u ≠ none ↔
    ((P.frame u).a ∧ (P.frame u).d) ∨ ((P.frame u).b ∧ (P.frame u).c) := by
  constructor
  · intro h
    obtain ⟨j,tj⟩ := Option.ne_none_iff_exists'.mp h
    let σ : Bits G v x l c := fun _ => false
    by_cases ad : mask c u = (f B).1
    · have ne := (P.flip_at_tag σ j u).mpr tj
      right
      rcases P.bc_two ad σ with s|s <;> rcases P.bc_two ad (toggleAt j σ) with t|t
      · exact (ne (s.trans t.symm)).elim
      · exact ⟨⟨σ,s⟩,⟨_,t⟩⟩
      · exact ⟨⟨_,t⟩,⟨σ,s⟩⟩
      · exact (ne (s.trans t.symm)).elim
    left
    rcases P.ad_swap ad tj σ with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨⟨σ,a⟩,⟨_,b⟩⟩
    · exact ⟨⟨_,b⟩,⟨σ,a⟩⟩
  rintro (⟨⟨ξ,t⟩,⟨η,g⟩⟩|⟨⟨ξ,t⟩,⟨η,g⟩⟩) pin <;>
    have eq : P.start ξ u = P.start η u := by simp [Panel.start,realize,pin,BitFiber.read]
  all_goals exact nomatch P.chart.separate (t.symm.trans (eq.trans g))

theorem Panel.frame_pass (P : Panel G v x l f c) : (P.frame u).roam ↔ P.passable u := by
  unfold Frame.roam Panel.passable
  rw [P.frame_free,← P.frame_ad]
  unfold Frame.ad
  grind only

theorem Panel.frame_root_of_five (P : Panel G v x l f c) (hs : Fixed.Stuck5 G v x f (P.start σ))
    (m : u ∈ l) : (P.frame u).root ↔ Reach (cut G v).edge c (x r) u := by
  have rpin : tag (cut G v).edge (lanePin x l) c (x r) = none := tag_pin _ _ (.inr ⟨r,rfl⟩)
  constructor
  · rintro ⟨side,ad,single⟩
    have pin : tag (cut G v).edge (lanePin x l) c u = none := by
      apply byContradiction
      intro free
      rcases P.frame_free.mp free with q|q
      · exact single q
      · exact (P.frame_good u).mp ad (.inl q.1)
    have neq := P.frame_ad.mp ad
    exact P.pinned_to_r_of_five hs neq m pin side
  intro walk
  have rA : (P.frame (x r)).a :=
    ⟨σ,(Twin.chart_of_same P.chart (valid (pin := lanePin x l) P.proper σ).2.1).read r⟩
  have ad := P.frame_ad.mp (.inl rA)
  have pin := (tag_eq (lanePin x l) walk).symm.trans rpin
  exact ⟨P.pass_reach (.inl ad) walk,P.frame_ad.mpr
    (fun h => ad ((mask_along walk).trans h)),fun q => P.frame_free.mpr (.inl q) pin⟩

theorem Panel.frame_root (P : Panel G v x l f c) (hs : P.live σ)
    (m : u ∈ l) : (P.frame u).root ↔ Reach (cut G v).edge c (x r) u :=
  P.frame_root_of_five hs.1 m

theorem Panel.frame_link (P : Panel G v x l f c) (e : (cut G v).edge u z) :
    (P.frame u).link (P.frame z) := by
  have rule {a b : Ink} (left : ∀ ξ, P.start ξ u = f a ∨ P.start ξ u = f b)
      (right : ∀ ξ, P.start ξ z = f a ∨ P.start ξ z = f b) :
      (P.can u a ↔ P.can z b) ∧ (P.can u b ↔ P.can z a) := by
    have ne (ξ) := (valid (pin := lanePin x l) P.proper ξ).1 _ _ e
    constructor <;> constructor <;> rintro ⟨ξ,k⟩
    · exact ⟨ξ,(right ξ).resolve_left (fun h => ne ξ (k.trans h.symm))⟩
    · exact ⟨ξ,(left ξ).resolve_right (fun h => ne ξ (h.trans k.symm))⟩
    · exact ⟨ξ,(right ξ).resolve_right (fun h => ne ξ (k.trans h.symm))⟩
    · exact ⟨ξ,(left ξ).resolve_left (fun h => ne ξ (h.trans k.symm))⟩
  exact ⟨fun a b => rule (P.ad_two (P.frame_ad.mp a)) (P.ad_two (P.frame_ad.mp b)),
    fun a b => rule (P.bc_two (P.frame_bc.mp a)) (P.bc_two (P.frame_bc.mp b)),
    fun a b => P.region_same ((Walk.start (P.frame_pass.mp a)).step (.inl e) (P.frame_pass.mp b))⟩

theorem Panel.frame_mixed (P : Panel G v x l f c)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    Frame.mixed (P.frame a) (P.frame b) (P.frame d) := by
  let ξ : Bits G v x l c := fun _ => false
  have ok := (valid (pin := lanePin x l) P.proper ξ).1
  have pigeon {i j : Color} (p : P.start ξ a = i ∨ P.start ξ a = j)
      (q : P.start ξ b = i ∨ P.start ξ b = j) (s : P.start ξ d = i ∨ P.start ξ d = j) : False := by
    have l₁ : P.start ξ a ≠ P.start ξ b := ok _ _ ab
    have l₂ : P.start ξ b ≠ P.start ξ d := ok _ _ bd
    have l₃ : P.start ξ d ≠ P.start ξ a := ok _ _ da
    grind only
  rw [Frame.mixed,P.frame_ad,P.frame_ad,P.frame_ad,P.frame_bc,P.frame_bc,P.frame_bc]
  constructor <;> apply byContradiction <;> intro no
  · simp only [not_or,ne_eq,not_not] at no
    exact pigeon (P.bc_two no.1 ξ) (P.bc_two no.2.1 ξ) (P.bc_two no.2.2 ξ)
  simp only [not_or] at no
  exact pigeon (P.ad_two no.1 ξ) (P.ad_two no.2.1 ξ) (P.ad_two no.2.2 ξ)

end Xinghan.Joint
