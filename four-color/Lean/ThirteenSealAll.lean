import ThirteenDuet

/-! 外圈的两个非零项在 r 到 s 和 t 到 p 上。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse Supports)
open Xinghan.Shadow (Seat Ink Chart)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Walk)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin Wheel Good)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (border Edge)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {σ τ : Bits G v x l c} {i j : K G v x l c}
variable {fs : List (Ten.Face V)} {u w g h : V} {c' : V → Color} {P : Setup G v x l f c}
variable {Q : Setup G v x l f c'}

theorem Panel.pin_letter (P : Panel G v x l f c) (j : Seat) (k : Ink) (e : c (x j) = f k) :
    P.frame (x j) = ⟨k = A,k = B,k = C,k = D,P.rSide (x j)⟩ := by
  have get (t : Ink) : P.can (x j) t ↔ k = t := by
    have obs (ξ) : P.start ξ (x j) = c (x j) :=
      (valid (pin := lanePin x l) P.proper ξ).2.1 _ (.inr ⟨j,rfl⟩)
    exact ⟨fun ⟨ξ,h⟩ => P.chart.separate (e.symm.trans ((obs ξ).symm.trans h)),
      fun w => ⟨fun _ => false, (obs _).trans (e.trans (congrArg f w))⟩⟩
  exact Frame.expand ⟨get A,get B,get C,get D,Iff.rfl⟩

theorem Panel.pin_banks_of_five (P : Panel G v x l f c) (hs : Fixed.Stuck5 G v x f (P.start σ)) :
    ¬P.rSide (x p) ∧ P.rSide (x r) ∧ ¬P.rSide (x t) := by
  have ar : P.can (x r) A := ⟨σ,(Twin.chart_of_same P.chart
    (valid (pin := lanePin x l) P.proper σ).2.1).read r⟩
  have dt : P.can (x t) D := ⟨σ,(Twin.chart_of_same P.chart
    (valid (pin := lanePin x l) P.proper σ).2.1).read t⟩
  have left : P.passable (x t) := .inl (P.frame_ad.mp (.inr dt))
  have right : P.passable (x r) := .inl (P.frame_ad.mp (.inl ar))
  exact ⟨fun h => P.rim_barrier_of_five hs (h.step (.inr (P.wheel.edge t)) left),
    Walk.start right,P.rim_barrier_of_five hs⟩

theorem Panel.pin_banks (P : Panel G v x l f c) (hs : P.live σ) :
    ¬P.rSide (x p) ∧ P.rSide (x r) ∧ ¬P.rSide (x t) :=
  P.pin_banks_of_five hs.1

noncomputable def ViewPair.index (i j : ViewPair) : Int :=
  unitOf (i.cross j) - unitOf (j.cross i)

theorem ViewPair.reverse_index (i j : ViewPair) : i.index j = -j.index i := by
  unfold index
  omega

noncomputable def Panel.sector (P : Panel G v x l f c) (Q : Panel G v x l f c') (a b : V) :=
  (P.see Q a).index (P.see Q b)

theorem Panel.sector_rim (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (hs : P.live σ) {η : Bits G v x l c'} (ht : Q.live η) :
    lineSum (P.sector Q) (border x) = 2 := by
  obtain ⟨lp,rp,tp⟩ := P.pin_banks hs
  obtain ⟨lq,rq,tq⟩ := Q.pin_banks ht
  have le := P.pin_letter p A (P.chart.read p)
  have re := Q.pin_letter p A (Q.chart.read p)
  have lb := P.pin_letter q B (P.chart.read q)
  have rb := Q.pin_letter q B (Q.chart.read q)
  have lr := P.pin_letter r A (P.chart.read r)
  have rr := Q.pin_letter r A (Q.chart.read r)
  have lc := P.pin_letter s C (P.chart.read s)
  have rc := Q.pin_letter s C (Q.chart.read s)
  have ld := P.pin_letter t D (P.chart.read t)
  have rd := Q.pin_letter t D (Q.chart.read t)
  simp [lineSum,border,sector,see,le,re,lb,rb,lr,rr,lc,rc,ld,rd,lp,rp,tp,lq,rq,tq,
    ViewPair.index,unitOf,ViewPair.cross,ViewPair.leftBank,ViewPair.rightBank,ViewPair.swap,
    ViewPair.east,ViewPair.west,ViewPair.north,ViewPair.south,Frame.la,Frame.lb,Frame.lc,
    Frame.ld,Frame.ra,Frame.rd]

/-!
# 两组掩码的边界矛盾

每条有向边在每个邻接的三角面里都只有一个有向延续。
这一点给出三角形上的整数闭合，和五边界上的两个同向单位矛盾。
-/

theorem ViewPair.flat_index {i j k : ViewPair} (h : i.triangle j k) :
    i.index j + j.index k + k.index i = 0 := by
  have left {i j k : ViewPair} (g : i.triangle j k) (m : i.cross j) :
      i.index j + j.index k + k.index i = 0 := by
    obtain ⟨t,both,n,l,r⟩ := ViewPair.follow g m
    rcases t with u|u
    · have v : ¬k.cross j := fun v => both ⟨u,v⟩
      simp [index,unitOf,m,n,l,r,u,v]
    · have v : ¬i.cross k := fun v => both ⟨v,u⟩
      simp [index,unitOf,m,n,l,r,u,v]
  have one {i j k : ViewPair} (g : i.triangle j k)
      (m : i.cross j ∨ j.cross k ∨ k.cross i) :
      i.index j + j.index k + k.index i = 0 := by
    rcases m with t|t|t
    · exact left g t
    · have := left (ViewPair.rot g) t
      omega
    · have := left (ViewPair.rot (ViewPair.rot g)) t
      omega
  by_cases pos : i.cross j ∨ j.cross k ∨ k.cross i
  · exact one h pos
  by_cases neg : j.cross i ∨ i.cross k ∨ k.cross j
  · have := one (ViewPair.symm h) neg
    have := reverse_index i j
    have := reverse_index j k
    have := reverse_index k i
    omega
  simp only [not_or] at pos neg
  simp [index,unitOf,pos.1,pos.2.1,pos.2.2,neg.1,neg.2.1,neg.2.2]

def RimLaw (E : V → V → Prop) (x : Seat → V) : Prop :=
  ∀ W : V → V → Int, (∀ a b, W a b = -W b a) →
    (∀ a b d, E a b → E b d → E d a → W a b + W b d + W d a = 0) →
    lineSum W (border x) = 0

theorem surface_rim {E : V → V → Prop} (surface : Surface E x fs) :
    RimLaw E x := by
  intro W skew flat
  let w := fun e : Edge V => W e.1 e.2
  have zero := Ten.sum_faces w fs (fun t m =>
    flat _ _ _ (surface.1 t m).1 (surface.1 t m).2.1 (surface.1 t m).2.2)
  obtain ⟨inner,order⟩ := surface.2
  have h := Ten.perm_sum (order.map w)
  simp only [List.map_append,List.sum_append,Ten.sum_opposite w skew inner,zero] at h
  change ((border x).map w).sum = 0
  omega

theorem span_rim (w : Fixed.Wheel G v x) (fill : TriangleSpan (cut G v).edge) :
    RimLaw (cut G v).edge x := by
  intro W skew flat
  obtain ⟨φ,grad⟩ := TriangleSpan.exact (H := cut G v) fill skew flat
  have one (j : Seat) : W (x j) (x (Shadow.next j)) = φ (x (Shadow.next j)) - φ (x j) :=
    grad _ _ (w.edge j)
  have a := one p
  have b := one q
  have d := one r
  have e := one s
  have g := one t
  simp only [lineSum,border,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Shadow.next] at *
  omega

/-- 这里没有限制第一位图样的数目。任何两组实现之间，若五步在两个方向
逐点覆盖各自能取到的颜色，就能双重复用。 -/
theorem Panel.pair_double (P : Panel G v x l f c) (Q : Panel G v x l f c')
    (dual : P.partner Q) (rim : RimLaw (cut G v).edge x) : DoubleUse G v := by
  apply byContradiction
  intro bad
  have eq := P.sector_rim Q (P.all_live_of_bad bad (fun _ => false))
    (Q.all_live_of_bad bad (fun _ => false))
  have zero := rim (P.sector Q) (fun _ _ => ViewPair.reverse_index _ _)
    (fun _ _ _ ab bd da => ViewPair.flat_index (P.view_triangle (Q := Q) bad dual ab bd da))
  omega

def Setup.partner (_ : Setup G v x l f c) (_ : Setup G v x l f c') :=
  Same (lanePin x l) c c' ∧ mask c ≠ mask c'

theorem Setup.partner_rev (P : Setup G v x l f c) (dual : P.partner Q) : Q.partner P :=
  ⟨fun _ m => (dual.1 _ m).symm,Ne.symm dual.2⟩

theorem Setup.half_into (P : Setup G v x l f c) (dual : P.partner Q)
    (hs : P.live σ) : Cell (cut G v).edge (lanePin x l) c' (P.half σ) := by
  obtain ⟨ok,pin,ne⟩ := P.half_other hs
  refine ⟨ok,fun u m => (pin u m).trans (dual.1 u m).symm,?_⟩
  obtain ⟨m,n,h⟩ := P.masks
  have a := h c P.proper (fun _ _ => rfl)
  have b := h c' Q.proper dual.1
  have d := h (P.half σ) ok pin
  have := dual.2
  grind only

theorem Setup.all_mid (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (dual : P.partner Q) (ξ : Bits G v x l c') :
    ∃ σ, P.half σ = Q.start ξ := by
  let τ : Bits G v x l c := fun _ => false
  obtain ⟨_,pin,eq⟩ := P.half_into (Q := Q) dual (P.all_live_of_bad bad τ)
  obtain ⟨ok,t,m⟩ := valid (pin := lanePin x l) Q.proper ξ
  exact P.half_onto (σ := τ) bad ⟨ok,fun u k => (t u k).trans (pin u k).symm,m.trans eq.symm⟩

theorem Setup.projects (P : Setup G v x l f c) (bad : ¬ DoubleUse G v)
    (dual : P.partner Q) : P.panel.projects Q.panel := by
  have sub (ξ) : mask (P.panel.half ξ) = mask c' :=
    (P.half_into (Q := Q) dual (P.all_live_of_bad bad ξ)).2.2
  refine ⟨dual.1,fun _ ξ => ⟨⟨ξ,sub ξ⟩,rfl⟩,?_⟩
  intro u η
  obtain ⟨σ,m⟩ := P.all_mid (Q := Q) bad dual η
  exact ⟨⟨σ,sub σ⟩,congrFun m u⟩

/-- 无长度界。只要五边界上所有三角形闭合的整数边权也闭合，就有双重复用。 -/
theorem Setup.rim_double (P : Setup G v x l f c) (rim : RimLaw (cut G v).edge x) :
    DoubleUse G v := by
  apply byContradiction
  intro bad
  let σ : Bits G v x l c := fun _ => false
  have hs := P.all_live_of_bad bad σ
  have Q := P.other_setup hs
  have dual : P.partner Q := ⟨(P.half_other hs).2.1,Ne.symm (P.half_other hs).2.2⟩
  exact bad (P.panel.pair_double Q.panel ⟨P.projects (Q := Q) bad dual,
    Q.projects (Q := P) bad (P.partner_rev (Q := Q) dual)⟩ rim)

theorem Setup.two_masks_double (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) : DoubleUse G v :=
  P.rim_double (surface_rim surface)

theorem Setup.filled_double (P : Setup G v x l f c)
    (fill : TriangleSpan (cut G v).edge) : DoubleUse G v :=
  P.rim_double (span_rim P.wheel fill)

/-!
# 去掉两块假设以后留下的必要条件

这里的量词先取一份真实着色，再任取一张布尔图样。没有出口时还可以避开它
和起点图样，得到第三张。特别地，q、s 两色合为第一位时，至少有三种投影。
-/

theorem escape_two (wheel : Wheel G v x) (finite : Supports (cut G v) l)
    (proper : Good G v c) (chart : Chart (c ∘ x) p f) (pair : (f B).1 = (f C).1)
    (rim : RimLaw (cut G v).edge x) (bad : ¬ DoubleUse G v) (m n : V → Bool) :
    ∃ d, Good G v d ∧ Same (lanePin x l) c d ∧ mask d ≠ m ∧ mask d ≠ n := by
  apply byContradiction
  intro no
  have both : TwoMasks (cut G v).edge (lanePin x l) c m n := by
    intro d ok same
    exact or_iff_not_imp_left.mpr fun k => byContradiction fun j => no ⟨d,ok,same,k,j⟩
  have P : Setup G v x l f c := ⟨wheel,finite,proper,chart,pair,m,n,both⟩
  exact bad (P.rim_double rim)

theorem three_masks (wheel : Wheel G v x) (finite : Supports (cut G v) l)
    (proper : Good G v c) (chart : Chart (c ∘ x) p f) (pair : (f B).1 = (f C).1)
    (surface : Surface (cut G v).edge x fs) (bad : ¬ DoubleUse G v) :
    ∃ d e, Good G v d ∧ Good G v e ∧ Same (lanePin x l) c d ∧ Same (lanePin x l) c e ∧
      mask d ≠ mask c ∧ mask e ≠ mask c ∧ mask e ≠ mask d := by
  have more := escape_two wheel finite proper chart pair (surface_rim surface) bad
  obtain ⟨d,hd,sd,dc,_⟩ := more (mask c) (mask c)
  obtain ⟨e,he,se,ec,ed⟩ := more (mask c) (mask d)
  exact ⟨d,e,hd,he,sd,se,dc,ec,ed⟩

end Xinghan.Joint
