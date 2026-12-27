import ThirteenReserve

/-! 另一份记录中，如果这个内点连续六次为 A，备用入口与内点之间不能补出第三点。 -/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp Time Clock Avoid recent Edge sides border Face)
open Xinghan.ReturnOrder (Frozen)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i j : K G v x l c} {fs : List (Ten.Face V)} {u z w y g h : V} {ρ : Bits G v x l c}

theorem quiet_impossible {u y w : Time → Ink}
    (ou : Clock u) (au : Avoid (stamp u)) (oy : OpenTime y) (ow : OpenTime w)
    (uy : ∀ k, u k ≠ y k) (uw : ∀ k, u k ≠ w k) (yw : ∀ k, y k ≠ w k)
    (u0 : u 0 = A) (u1 : u 1 = A)
    (y0 : y 0 = B) (y8 : stamp y 8)
    (y2 : ¬ stamp y 2) (y3 : ¬ stamp y 3) (y4 : ¬ stamp y 4) (y5 : ¬ stamp y 5)
    (tail : (w 0 = B ∨ w 0 = C ∨ stamp w 8 ∨ stamp w 9) →
      ((w 0 = B ∧ stamp w 8) ∨ (w 0 = C ∧ stamp w 9))) : False := by
  have o : OpenTime u := fun k _ => ou k
  have v : ¬ stamp y 0 := by simp [stamp,y0]
  have y1 : ¬ stamp y 1 := fun e => nomatch ((oy 0 (by decide)).2.mpr y0).symm.trans e
  have y6 : ¬ stamp y 6 := fun e => (oy.gap 6 (by decide) e).2 y8
  have y7 : ¬ stamp y 7 := fun e => (oy.gap 7 (by decide) e).1 y8
  have a0 : ¬ stamp u 0 := by simp [stamp,u0]
  have a1 : ¬ stamp u 1 := by simp [stamp,u1]
  have u2 : stamp u 2 := by
    have r := open_cover o oy uy 0 (by decide)
    unfold recent at r
    grind only
  have u5 : stamp u 5 := by
    have k := ou.sparse 2 u2
    have r := open_cover o oy uy 3 (by decide)
    unfold recent at r
    grind only
  have w2 : ¬ stamp w 2 := fun e => uw 2 (Eq.trans u2 (Eq.symm e))
  have w5 : ¬ stamp w 5 := fun e => uw 5 (Eq.trans u5 (Eq.symm e))
  have w8 : ¬ stamp w 8 := fun e => yw 8 (Eq.trans y8 (Eq.symm e))
  have w0 : w 0 = D ∨ w 0 = C := by
    have na : w 0 ≠ A := fun e => uw 0 (u0.trans e.symm)
    have nb : w 0 ≠ B := fun e => yw 0 (y0.trans e.symm)
    cases h : w 0 <;> grind only
  have c1 (wc : w 0 = C) : stamp w 1 := by
    have a : w 1 ≠ A := fun k => uw 1 (u1.trans k.symm)
    have b : w 1 ≠ B := fun k => nomatch wc.symm.trans ((ow 0 (by decide)).1.mp k)
    have c : w 1 ≠ C := fun k => nomatch wc.symm.trans ((ow 0 (by decide)).2.mp k)
    unfold stamp
    cases k : w 1 <;> grind only
  have g0 := ow.gap 0 (by decide)
  have g1 := ow.gap 1 (by decide)
  have g3 := ow.gap 3 (by decide)
  have g4 := ow.gap 4 (by decide)
  have g6 := ow.gap 6 (by decide)
  have g7 := ow.gap 7 (by decide)
  have e := open_cover oy ow yw 1 (by decide)
  have r := open_cover oy ow yw 2 (by decide)
  have s := open_cover oy ow yw 4 (by decide)
  have t := open_cover oy ow yw 5 (by decide)
  have m := open_cover o ow uw 7 (by decide)
  have k := ou.sparse 5 u5
  obtain ⟨u8,u9⟩ := au
  unfold recent at e r s t m
  rcases w0 with h|h
  · have a : stamp w 0 := h
    have n : ¬ stamp w 9 := fun g =>
      (tail (.inr (.inr (.inr g)))).elim (fun f => w8 f.2) (fun f => nomatch h.symm.trans f.1)
    grind only
  have a := c1 h
  have j := (tail (.inr (.inl h))).resolve_left (fun f => w8 f.2)
  grind only

theorem Setup.hit_static_five (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ) (m : y ∈ l)
    (hit : runHit G v x f (P.start σ) 4 y) :
    P.history σ y 5 = P.history τ y 5 := by
  have mark : tag (cut G v).edge (lanePin x l) (P.half σ) y = none :=
    (tag_eq (lanePin x l) (P.hit_four_reach hs hit)).symm.trans (tag_pin _ _ (.inr ⟨r,rfl⟩))
  exact P.chart.separate (((P.five_color_at hs m).trans (P.half_static hs ht mark).symm).trans
    (P.five_color_at ht m).symm)

/-! 两种起点都经同一备用入口时，从该入口走向某一事件的内点必在时刻四取 D。 -/

theorem Setup.change_feed (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (diff : σ i ≠ τ i) (feed : P.feeds σ i z y) :
    (P.history σ y 0 = C ∧ stamp (P.history σ y) 9) ∧
    (P.history τ y 0 = B ∧ stamp (P.history τ y) 8) := by
  have m := (P.finite.2 _ _ feed.2.2.1).2
  have yc := P.chart.separate ((P.history_ink hs 0 (by decide) _).trans feed.2.1)
  have c' := (P.seam_ends hs feed.1 go m).resolve_left (fun t => nomatch yc.symm.trans t.1)
  have ct := (P.start_inside feed.1 τ).resolve_right (fun g =>
    diff ((P.bit_eq (P.owner_tag feed.1).2).mp (feed.2.1.trans g.symm)))
  have yb := P.chart.separate ((P.history_ink ht 0 (by decide) _).trans ct)
  exact ⟨c',(P.seam_ends ht feed.1 go' m).resolve_right (fun t => nomatch yb.symm.trans t.1)⟩

theorem Setup.feed_start (P : Setup G v x l f c)
    (hs : P.live σ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (go : P.out σ i ≠ σ i)
    (feed : P.feeds σ i z y) (yc : P.history σ y 0 = C) (y9 : stamp (P.history σ y) 9) :
    stamp (P.history σ y) 1 ∧ ¬ stamp (P.history σ y) 5 := by
  obtain ⟨b,by',d,bd,e⟩ := feed.2.2.2
  have db := P.collar_symm bd
  have b3 := e.2.2.2
  have b7 := (Ten.seven_edge (P.collar_pair hs db) (P.collar_avoid hs db)
    (P.collar_avoid hs bd)).resolve_left ((P.collar_clock hs db).sparse 6 e.2.1).1
  have bu := (P.ad_two bd.1 σ).resolve_right
    (fun k => (P.collar_pair hs db).1 0 e.1 ((P.initial_d hs).mpr k))
  have ba := P.chart.separate ((P.history_ink hs 0 (by decide) _).trans bu)
  have b1 : ¬ stamp (P.history σ b) 1 := fun m => ((P.collar_clock hs bd).sparse 1 m).2 b3
  have hb := (P.opening hs bd).1.mpr ⟨(P.collar_pair hs db).1 0 e.1,b1⟩
  have y1 := (P.first_c_hit hs yc).mp (P.adj_hits hs 0 (by decide) by' (.inr yc) hb)
  obtain ⟨w,bw,yw⟩ := P.next_triangle surface links bd feed.1 by'
  obtain ⟨mb,my⟩ := P.finite.2 _ _ by'
  have mw := (P.finite.2 _ _ yw).2
  exact ⟨y1,fun y5 => forbid_five (P.open_time hs mb) (P.open_time hs my)
    (P.open_time hs mw) (P.time_ne hs bw) (P.time_ne hs yw) b3 b7 y1 y5 y9
    (P.third_tail hs go feed.1 yw) ba yc⟩

theorem Setup.feed_four (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (gate : P.gateAt fs i z u) (feed : P.feeds σ i z y)
    (other : runHit G v x f (P.start τ) 0 z) :
    stamp (P.history σ y) 4 := by
  obtain ⟨⟨yc,y9⟩,yb,y8⟩ := P.change_feed hs ht go go' diff feed
  obtain ⟨y1,y5⟩ := P.feed_start hs surface links go feed yc y9
  have zy := feed.2.2.1
  obtain ⟨mz,my⟩ := P.finite.2 _ _ zy
  have zu := P.actual_gate surface gate
  obtain ⟨w,zw,yw⟩ := P.next_triangle surface links zu feed.1 zy
  have za := (P.ad_two zu.1 τ).resolve_right
    (fun d => ((P.opening ht zu).1.mp other).1 ((P.initial_d ht).mpr d))
  obtain ⟨z0,z1⟩ := P.a_first ht za other
  apply byContradiction
  intro y4
  have pair := (P.open_time hs my).gap 1 (by decide) y1
  have m : runHit G v x f (P.start σ) 4 y := by
    have k := P.quiet_four hs my
    unfold quietAt winPulse at k
    grind only
  have mt := (P.half_hit hs ht my).mp m
  have ot : ¬ stamp (P.history τ y) 5 := fun h =>
    y5 ((P.hit_static_five hs ht my m).trans h)
  have ⟨n2,n3,n4⟩ : ¬ stamp (P.history τ y) 2 ∧ ¬ stamp (P.history τ y) 3 ∧
      ¬ stamp (P.history τ y) 4 := by
    have k := P.quiet_four ht my
    unfold quietAt winPulse at k
    grind only
  obtain ⟨cz,az⟩ := P.ad_clock ht zu.1 mz
  exact quiet_impossible cz az (P.open_time ht my) (P.open_time ht (P.finite.2 _ _ yw).2)
    (P.time_ne ht zy) (P.time_ne ht zw) (P.time_ne ht yw) z0 z1 yb y8 n2 n3 n4 ot
    (P.third_tail ht go' feed.1 yw)

theorem Setup.feed_signal (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (gate : P.gateAt fs i z u) (feed : P.feeds σ i z y)
    (other : runHit G v x f (P.start τ) 0 z) :
    P.syncH σ z = 1 ∧ ¬ fanBit (P.history σ y) ∧ fanBit (P.history τ y) := by
  obtain ⟨⟨yc,y9⟩,yb,_⟩ := P.change_feed hs ht go go' diff feed
  have y4 := P.feed_four hs ht surface links go go' diff gate feed other
  have zy := feed.2.2.1
  obtain ⟨mz,my⟩ := P.finite.2 _ _ zy
  have zu := P.actual_gate surface gate
  have ym : dimAt (stamp (P.history σ y)) := .inr y4
  have tm := (P.same_dim hs ht my).mp ym
  refine ⟨?_,by simp [fanBit,yc,ym],iff_of_true yb tm⟩
  have z1 := ((P.opening ht zu).1.mp other).2
  have z0 := ((P.opening ht zu).1.mp other).1
  have cz := P.collar_clock ht zu
  have z2 : stamp (P.history τ z) 2 := by
    apply byContradiction
    intro n
    have a : P.history τ z 2 = A :=
      not_not.mp (mt (cz.notA 0).mpr (not_or.mpr ⟨z0,not_or.mpr ⟨z1,n⟩⟩))
    have t := (P.open_time ht my).gap 2 (by decide)
      (b_second (P.open_time ht my) yb (fun g => P.hist_ne ht zy 2 (a.trans g.symm)))
    exact tm.elim t.1 t.2
  have o := P.open_time hs my
  have y6 := (o.gap 4 (by decide) y4).2
  have y7 : ¬ stamp (P.history σ y) 7 := fun m => (o.gap 7 (by decide) m).2 y9
  have y8 : ¬ stamp (P.history σ y) 8 := fun m => nomatch
    ((o 8 (by decide)).1.mpr m).symm.trans y9
  have z5 : ¬ stamp (P.history σ z) 5 := by
    intro m
    have k := (P.collar_clock hs zu).sparse 5 m
    have n := (P.collar_avoid hs zu).1
    have c := open_cover (P.open_time hs mz) o (P.time_ne hs zy) 6 (by decide)
    unfold recent at c
    grind only
  rw [P.equal_H hs ht mz,P.hinge_iff ht mz]
  obtain ⟨z3,z4⟩ := cz.sparse 2 z2
  refine ⟨z3,z4,fun h => ?_⟩
  have t := h.mp z2
  have hit : runHit G v x f (P.start τ) 4 z := by
    have k := P.quiet_four ht mz
    unfold quietAt winPulse at k
    grind only
  exact z5 ((P.hit_static_five ht hs mz hit).symm.trans t)

/-! 顶点链接未必是一个简单圈。分别给两个扇区赋值，按面计流量，
即可在每个非空扇区中找到一次正向出现。 -/

noncomputable def Setup.ray (P : Setup G v x l f c)
    (i : K G v x l c) (u : V) (S : V → Prop) (a b : V) : Int :=
  unitOf (P.owner a = some i ∧ S a ∧ b = u) -
  unitOf (P.owner b = some i ∧ S b ∧ a = u)

noncomputable def Setup.fronts (P : Setup G v x l f c)
    (i : K G v x l c) (u : V) (S : V → Prop) (T : List (Face V)) :=
  (T.map (fun t => max (lineSum (P.ray i u S) (sides t)) 0)).sum

theorem Setup.front_pos (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (out : P.owner u ≠ some i) (next : P.outNeighbor i u) (S : V → Prop)
    (uy : (cut G v).edge u y) (my : P.owner y = some i) (hit : S y) :
    1 ≤ P.fronts i u S fs := by
  let R := P.ray i u S
  have skew (a b) : R a b = -R b a := by unfold R Setup.ray; omega
  obtain ⟨z,uz,nz⟩ := next
  obtain ⟨a,b,⟨ma,sa⟩,nb,f⟩ := links u (fun w => P.owner w = some i ∧ S w)
    ⟨_,uy,my,hit⟩ ⟨_,uz,fun t => nz t.1⟩
  have an : a ≠ u := fun e => out (e ▸ ma)
  have bn : b ≠ u := by
    rintro rfl
    rcases f with (t|t|t)|(t|t|t)
    · exact (cut G v).irr _ (surface.1 _ t).2.1
    · exact (cut G v).irr _ (surface.1 _ t).1
    · exact (cut G v).irr _ (surface.1 _ t).2.2
    · exact (cut G v).irr _ (surface.1 _ t).2.1
    · exact (cut G v).irr _ (surface.1 _ t).1
    · exact (cut G v).irr _ (surface.1 _ t).2.2
  have au : R a u = 1 := by simp [R,Setup.ray,unitOf,ma,sa,out]
  have ub : R u b = 0 := by simp [R,Setup.ray,unitOf,nb,out]
  have ba : R b a = 0 := by simp [R,Setup.ray,unitOf,an,bn]
  have lively : ∃ t ∈ fs, lineSum R (sides t) ≠ 0 := by
    have ua := skew u a
    have bu := skew b u
    have ab := skew a b
    rcases f with (t|t|t)|(t|t|t) <;> refine ⟨_,t,?_⟩ <;>
      simp only [lineSum,sides,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] <;> omega
  have rim (j k : Seat) : R (x j) (x k) = 0 := by
    simp [R,Setup.ray,unitOf,P.rim_outside i j,P.rim_outside i k]
  have zero : lineSum R (border x) = 0 := by simp [lineSum,border,rim]
  obtain ⟨inner,order⟩ := surface.2
  let w := fun e : Edge V => R e.1 e.2
  have cancel : lineSum R (inner.map Prod.swap) = -lineSum R inner :=
    Ten.sum_opposite w skew inner
  have bal : lineSum R (fs.flatMap sides) =
      lineSum R (border x ++ inner ++ inner.map Prod.swap) := Ten.perm_sum (order.map w)
  rw [line_join,line_join,zero,cancel] at bal
  have count (T : List (Face V)) :
      0 ≤ 2 * P.fronts i u S T - lineSum R (T.flatMap sides) ∧
      ((∃ t ∈ T, lineSum R (sides t) ≠ 0) →
        0 < 2 * P.fronts i u S T - lineSum R (T.flatMap sides)) := by
    induction T with
    | nil => simp [Setup.fronts,lineSum]
    | cons t T ih =>
      have r : P.fronts i u S (t :: T) = max (lineSum R (sides t)) 0 + P.fronts i u S T := by
        simp [Setup.fronts,R]
      rw [r,List.flatMap_cons,line_join]
      constructor
      · omega
      rintro ⟨w,m,n⟩
      rcases List.mem_cons.mp m with eq|m
      · subst w; omega
      have h := ih.2 ⟨w,m,n⟩
      omega
  have := (count fs).2 lively
  omega

/-! 两个非空扇区需要至少两个有向起点，允许它们使用同一个顶点名。 -/

theorem Setup.two_sectors (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (out : P.owner u ≠ some i) (next : P.outNeighbor i u)
    (R S : V → Prop) (ru : R u)
    (uy : (cut G v).edge u y) (my : P.owner y = some i) (sy : S y)
    (uz : (cut G v).edge u z) (mz : P.owner z = some i) (sz : ¬ S z)
    (stay : ∀ a b, (cut G v).edge u a → (cut G v).edge a b → (cut G v).edge b u →
      P.owner a = some i → P.owner b = some i → (S a ↔ S b)) :
    2 ≤ lineSum (fun a _ => unitOf (R a)) (fs.flatMap (P.collarAt i)) := by
  let T (z : V) := ¬ S z
  let W (a : V) (_ : V) := unitOf (R a)
  let value (U : V → Prop) (a b : V) := unitOf (P.owner a = some i ∧ U a ∧ b = u)
  have step {a b d : V} (ab : (cut G v).edge a b) (bd : (cut G v).edge b d)
      (da : (cut G v).edge d a) :
      max (value S a b - value S d b) 0 + max (value T a b - value T d b) 0 ≤
        lineSum W (P.oppositeAt i a b d) := by
    have nn : 0 ≤ lineSum W (P.oppositeAt i a b d) := by
      unfold Setup.oppositeAt
      split
      · simpa [lineSum,W] using unit_nonneg (R b)
      simp [lineSum]
    by_cases eq : b = u
    · subst b
      by_cases ma : P.owner a = some i
      · by_cases md : P.owner d = some i
        · have same := stay a d ((cut G v).symm ab) ((cut G v).symm da)
            ((cut G v).symm bd) ma md
          simpa [value,T,same,ma,md] using nn
        have nu : P.owner u = none := by
          cases e : P.owner u with
          | none => rfl
          | some _ => exact (out (P.owners_along ma ab (P.owner_tag e).1)).elim
        have nd : P.owner d = none := by
          cases e : P.owner d with
          | none => rfl
          | some _ => exact (md (P.owners_along ma ((cut G v).symm da) (P.owner_tag e).1)).elim
        by_cases s : S a <;> simp [value,T,unitOf,ma,nu,nd,Setup.oppositeAt,lineSum,W,ru,s] <;> decide
      have ka := unit_nonneg (P.owner d = some i ∧ S d ∧ True)
      have kb := unit_nonneg (P.owner d = some i ∧ T d ∧ True)
      simp only [value,ma,false_and,show unitOf False = 0 by simp [unitOf]]
      omega
    simpa [value,eq,unitOf] using nn
  have face (a b d : V) (m : (a,b,d) ∈ fs) :
      max (lineSum (P.ray i u S) (sides (a,b,d))) 0 +
        max (lineSum (P.ray i u T) (sides (a,b,d))) 0 ≤
        lineSum W (P.collarAt i (a,b,d)) := by
    obtain ⟨ab,bd,da⟩ := surface.1 _ m
    have h := step ab bd da
    have k := step bd da ab
    have t := step da ab bd
    simp only [Setup.collarAt,line_join]
    simp only [value] at h k t
    simp only [lineSum,sides,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Setup.ray]
    unfold lineSum at h k t
    omega
  have bound (L : List (Face V)) (sub : L ⊆ fs) :
      P.fronts i u S L + P.fronts i u T L ≤ lineSum W (L.flatMap (P.collarAt i)) := by
    induction L with
    | nil => simp [Setup.fronts,lineSum]
    | cons t L ih =>
      obtain ⟨a,b,d⟩ := t
      have h := face a b d (sub List.mem_cons_self)
      have k := ih (fun _ j => sub (List.mem_cons_of_mem _ j))
      rw [List.flatMap_cons,line_join]
      simp only [Setup.fronts,List.map_cons,List.sum_cons] at k ⊢
      omega
  have l := P.front_pos surface links out next S uy my sy
  have r := P.front_pos surface links out next T uz mz sz
  exact Int.le_trans (by omega : 2 ≤ P.fronts i u S fs + P.fronts i u T fs) (bound fs (fun _ m => m))

/-! 两个外项都非零至少需要两次备用入口。合并内项与外项两条证据。 -/

theorem Setup.spare_twice_local (P : Setup G v x l f c)
    (hs : P.live σ) (hs' : P.live (toggleAt i σ))
    (ht : P.live τ) (ht' : P.live (toggleAt i τ))
    (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (nz : P.outerSum fs σ i ≠ 0) (nz' : P.outerSum fs τ i ≠ 0) :
    2 ≤ P.reserves fs σ τ i := by
  obtain ⟨_,_,z,u,_,_,_,gate,_,path,_⟩ := P.outer_bypass hs hs' surface links go nz
  obtain ⟨_,_,a,b,_,_,_,g,_,other,_⟩ := P.outer_bypass ht ht' surface links go' nz'
  have d : P.dualHit σ i z := P.prefix_hits path
  have k : P.dualHit τ i a := P.prefix_hits other
  have r : P.reserve σ τ i z := Or.inl (P.dual_spare hs hs' d)
  have h := P.flagCount_one (P.reserve σ τ i) hs surface gate r
  by_cases lo : P.reserves fs σ τ i = 1
  · have only := h.2 lo
    have az := only a b g (Or.inr (P.dual_spare ht ht' k))
    subst a
    obtain ⟨c,v,y,gv,sp,fd⟩ := P.first_relay hs hs' surface links nz
      (fun a b m x => (only a b m (.inl x)).symm ▸ d)
    obtain ⟨e,v',w,gv',sp',fd'⟩ := P.first_relay ht ht' surface links nz'
      (fun a b m x => (only a b m (.inr x)).symm ▸ k)
    have cz := only c v gv (.inl sp)
    have ez := only e v' gv' (.inr sp')
    subst c
    subst e
    obtain ⟨H,ny,_⟩ := P.feed_signal hs ht surface links go go' diff gate fd k.1
    obtain ⟨_,_,yw⟩ := P.feed_signal ht hs surface links go' go (Ne.symm diff) gate fd' d.1
    have e := P.actual_gate surface gate
    have out : P.owner z ≠ some i := fun h => e.1 (P.owner_tag h).1
    have next : P.outNeighbor i z := ⟨u,e.2.2.1,fun h => e.2.1 (P.owner_tag h).1⟩
    exact P.two_sectors surface links out next (P.reserve σ τ i)
      (fun a => fanBit (P.history σ a)) r fd'.2.2.1 fd'.1 yw fd.2.2.1 fd.1 ny
      (fun _ _ za ab bz ma mb => P.hinge_fan hs go za ab bz ma mb H)
  · unfold Setup.reserves at lo ⊢
    omega

theorem Setup.spare_twice (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i) (diff : σ i ≠ τ i)
    (nz : P.outerSum fs σ i ≠ 0) (nz' : P.outerSum fs τ i ≠ 0) :
    2 ≤ P.reserves fs σ τ i :=
  P.spare_twice_local (all σ) (all _) (all τ) (all _) surface links go go' diff nz nz'

theorem Setup.outer_pair_sixteen (P : Setup G v x l f c) (all : ∀ ξ, P.live ξ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.outerSum fs σ i ≠ 0) (nz' : P.outerSum fs τ i ≠ 0) :
    6 * (P.outerSum fs σ i).natAbs + 6 * (P.outerSum fs τ i).natAbs + 4 ≤
      (fs.flatMap (P.collarAt i)).length := by
  have := P.outer_reserve (all σ) (all _) (all τ) surface go go' same same' diff
  have := P.spare_twice all surface links go go' diff nz nz'
  omega

theorem Setup.pair_sixteen (P : Setup G v x l f c) (all : ∀ ξ, P.live ξ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.net fs σ i ≠ 0) (nz' : P.net fs τ i ≠ 0) :
    16 ≤ (fs.flatMap (P.collarAt i)).length := by
  have go : P.out σ i ≠ σ i := fun h => nz (P.net_zero fs h)
  have go' : P.out τ i ≠ τ i := fun h => nz' (P.net_zero fs h)
  by_cases n : P.innerSum fs σ i true = 0
  · have := P.inner_rigid (all σ) (all τ) surface go go' same same'
    have := P.integer_balance (all σ) surface go true
    have := P.integer_balance (all τ) surface go' true
    have := P.outer_pair_sixteen all surface links go go' same same' diff (by omega) (by omega)
    omega
  have := P.inner_pair_sixteen all surface go go' same same' diff
  omega

end Xinghan.Joint
