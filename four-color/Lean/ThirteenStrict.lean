import ThirteenToll

/-!
# 从三角形填充得到外部区域的分离

只要求闭走法的整数边链由实际三角形生成。左右都允许加反向边对，
因而来回折返本身不需要任何三角形。这条空间假设独立写出。
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Link Two)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface Integrates)
open Xinghan.Ten (stamp Time Edge)
open Xinghan.ReturnOrder (Frozen)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V} {f : Ink → Color}
variable {c : V → Color} {a b d e : V} {P : Setup G v x l f c} {σ τ : Bits G v x l c}
variable {i j : K G v x l c} {fs : List (Ten.Face V)} {u z w y g h : V} {ρ : Bits G v x l c}

theorem Setup.tag_walk (_P : Setup G v x l f c)
    (a' : tag (cut G v).edge (lanePin x l) c a = some j)
    (b' : tag (cut G v).edge (lanePin x l) c b = some j) :
    Reach (cut G v).edge c a b := by
  have ma := (tag_mem_iff j a).mp a'
  have mb := (tag_mem_iff j b).mp b'
  obtain ⟨o,_,e⟩ := j.property
  rw [e] at ma mb
  exact (Reduction.reverse_walk ma).append mb

theorem Setup.tag_mask (P : Setup G v x l f c)
    (a' : tag (cut G v).edge (lanePin x l) c a = some j)
    (b' : tag (cut G v).edge (lanePin x l) c b = some j) : mask c a = mask c b := by
  have path := P.tag_walk a' b'
  clear b'
  induction path with
  | start => rfl
  | step _ e _ ih => exact ih.trans (e.elim (fun h => h.2) (fun h => h.2.symm))

noncomputable def Setup.throat (P : Setup G v x l f c) (i j : K G v x l c)
    (a b : V) : Int :=
  unitOf (P.owner a = some i ∧ tag (cut G v).edge (lanePin x l) c b = some j) -
  unitOf (P.owner b = some i ∧ tag (cut G v).edge (lanePin x l) c a = some j)

theorem Setup.throat_closed (P : Setup G v x l f c) (ad : mask c u ≠ (f B).1)
    (tagged : tag (cut G v).edge (lanePin x l) c u = some j) (i : K G v x l c)
    (ab : (cut G v).edge a b) (bd : (cut G v).edge b d) (da : (cut G v).edge d a) :
    P.throat i j a b + P.throat i j b d + P.throat i j d a = 0 := by
  let L (z : V) := P.owner z = some i
  let R (z : V) := tag (cut G v).edge (lanePin x l) c z = some j
  have away (z) (h : R z) : mask c z ≠ (f B).1 := fun q => ad ((P.tag_mask tagged h).trans q)
  have excl (z) (e : L z) : ¬ R z := fun h => away _ h (P.owner_tag e).1
  have uniform {x y z} (xy : (cut G v).edge x y) (yz : (cut G v).edge y z)
      (zx : (cut G v).edge z x) (xx : L x) (yy : R y) : L z ∨ R z := by
    by_cases k : mask c z = (f B).1
    · exact .inl (P.owners_along xx ((cut G v).symm zx) k)
    have e := (Bool.eq_not_of_ne (away _ yy)).trans (Bool.eq_not_of_ne k).symm
    have p : Reach (cut G v).edge c y z := (here _ _ _).step (.inl ⟨yz,e⟩) trivial
    exact .inr ((tag_eq _ p).symm.trans yy)
  have h₁ := uniform ab bd da
  have h₂ := uniform bd da ab
  have h₃ := uniform da ab bd
  have k₁ := uniform ((cut G v).symm ab) ((cut G v).symm da) ((cut G v).symm bd)
  have k₂ := uniform ((cut G v).symm bd) ((cut G v).symm ab) ((cut G v).symm da)
  have k₃ := uniform ((cut G v).symm da) ((cut G v).symm bd) ((cut G v).symm ab)
  have xa := excl a
  have xb := excl b
  have xd := excl d
  change unitOf (L a ∧ R b) - unitOf (L b ∧ R a) +
    (unitOf (L b ∧ R d) - unitOf (L d ∧ R b)) +
    (unitOf (L d ∧ R a) - unitOf (L a ∧ R d)) = 0
  unfold unitOf
  grind only

theorem Setup.throat_exact (P : Setup G v x l f c)
    (fill : TriangleSpan (cut G v).edge) (ad : mask c u ≠ (f B).1)
    (tagged : tag (cut G v).edge (lanePin x l) c u = some j) (i : K G v x l c) :
    Integrates (cut G v).edge (P.throat i j) := by
  apply fill.exact
  · intro a b
    unfold Setup.throat
    omega
  · exact fun _ _ _ => P.throat_closed ad tagged i

/-! 若外部 AD 分量没有被 p 命中的入口，单翻这一分量不会切断通向 i 的旧 AC 路。 -/

theorem Setup.throat_constant (P : Setup G v x l f c)
    (ad : mask c u ≠ (f B).1) (tu : tag (cut G v).edge (lanePin x l) c u = some j)
    {φ : V → Int} (eq : ∀ b d, (cut G v).edge b d → P.throat i j b d = φ d - φ b)
    (ta : tag (cut G v).edge (lanePin x l) c a = some j) : φ a = φ u := by
  have free {b} (t : tag (cut G v).edge (lanePin x l) c b = some j) :
      P.owner b ≠ some i := fun h => ad ((P.tag_mask tu t).trans (P.owner_tag h).1)
  have w := P.tag_walk tu ta
  clear ta
  induction w with
  | start => rfl
  | @step b d path e _ ih =>
    have tb := (tag_eq (lanePin x l) path).symm.trans tu
    have td := (tag_eq (lanePin x l) (path.step e trivial)).symm.trans tu
    have h := eq b d (e.elim (fun g => g.1) (fun g => (cut G v).symm g.1))
    simp [Setup.throat,free tb,free td,unitOf] at h
    omega

theorem Setup.ad_next (P : Setup G v x l f c)
    (ad : mask c u ≠ (f B).1) (tu : tag (cut G v).edge (lanePin x l) c u = some j)
    (ta : tag (cut G v).edge (lanePin x l) c a = some j) (ne : a ≠ u) :
    P.outNeighbor i a := by
  have aa := fun h => ad ((P.tag_mask tu ta).trans h)
  have w := P.tag_walk tu ta
  cases w with
  | start => exact (ne rfl).elim
  | @step b _ _ e _ =>
    have en : (cut G v).edge a b ∧ mask c a = mask c b :=
      e.elim (fun g => ⟨(cut G v).symm g.1,g.2.symm⟩) (fun g => g)
    exact ⟨b,en.1,fun k => aa (en.2.trans (P.owner_tag k).1)⟩

theorem Setup.flip_at_tag (P : Setup G v x l f c) (σ : Bits G v x l c)
    (j : K G v x l c) (u : V) :
    P.start σ u ≠ P.start (toggleAt j σ) u ↔
      tag (cut G v).edge (lanePin x l) c u = some j := by
  rw [P.single_source (σ := σ) (τ := toggleAt j σ) (i := j) (fun _ n => (ReturnOrder.set_off _ _ n).symm)
    (by simp [toggleAt,ReturnOrder.set_at]) u,tag_mem_iff]

theorem Setup.protect_ac (P : Setup G v x l f c)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (ad : mask c u ≠ (f B).1) (tu : tag (cut G v).edge (lanePin x l) c u = some j)
    (grad : Integrates (cut G v).edge (P.throat i j))
    (u0 : P.start σ u = f D) (uy : (cut G v).edge u y) (my : P.owner y = some i)
    (path : Link (cut G v).edge (P.start σ) (f A) (f C) (x p) y)
    (no : ∀ a b, P.gateAt fs i a b → tag (cut G v).edge (lanePin x l) c a = some j →
      ¬ Link (cut G v).edge (P.start σ) (f A) (f C) (x p) a) :
    Link (cut G v).edge (P.start (toggleAt j σ)) (f A) (f C) (x p) y := by
  obtain ⟨φ,eq⟩ := grad
  have const := fun {a} => P.throat_constant (a := a) ad tu eq
  have outside : P.owner u ≠ some i := fun h => ad (P.owner_tag h).1
  have bound : φ y ≠ φ u := by
    have h := eq u y uy
    simp [Setup.throat,outside,my,tu,unitOf] at h
    omega
  have carry {a} (diff : φ a ≠ φ u) (ac : Two (P.start σ) (f A) (f C) a) :
      Two (P.start (toggleAt j σ)) (f A) (f C) a := by
    have h := not_not.mp (mt (P.flip_at_tag σ j a).mp (mt const diff))
    unfold Two at ac ⊢
    exact h ▸ ac
  clear my uy
  induction path with
  | start ac => exact .start (carry bound ac)
  | @step a b left step ac ih =>
    refine .step (ih ?_) step (carry bound ac)
    intro same
    have edge := Reduction.undirect step
    have d := eq a b edge
    have ne : a ≠ u := by
      rintro rfl
      rcases left.ends with h|h <;> exact nomatch P.chart.separate (u0.symm.trans h)
    have tagb : tag (cut G v).edge (lanePin x l) c b ≠ some j := mt const bound
    have key : P.owner b = some i ∧ tag (cut G v).edge (lanePin x l) c a = some j := by
      apply byContradiction
      intro nk
      simp [Setup.throat,tagb,unitOf,nk] at d
      omega
    obtain ⟨z,g⟩ := P.contact_gate surface links
      (fun ma => ad ((P.tag_mask tu key.2).trans (P.owner_tag ma).1))
      (P.ad_next ad tu key.2 ne) key.1 edge
    exact no a z g key.2 left

/-! 第 7、8 层之间的异侧第三点。若改色后它从 A 出发且仍连到 p，
它和第 8 层点就不能都落在半程 BC 组。 -/

theorem Setup.a_first (P : Setup G v x l f c) (hs : P.live σ)
    (old : P.start σ u = f A)
    (path : Link (cut G v).edge (P.start σ) (f A) (f C) (x p) u) :
    P.history σ u 0 = A ∧ P.history σ u 1 = A := by
  have ok := valid (pin := lanePin x l) P.proper σ
  have step : Roles.Step (P.history σ u 0) (P.history σ u 1)
      (runHit G v x f (P.start σ) 0 u) :=
    Fixed.role5_step P.wheel ok.1 (Twin.chart_of_same P.chart ok.2.1) hs.1 u 0 (by decide)
  have h : runHit G v x f (P.start σ) 0 u := path
  have start := P.chart.separate ((P.history_ink hs 0 (by decide) u).trans old)
  have k := Roles.touched step h
  grind only

theorem Setup.a_port (P : Setup G v x l f c) (hs : P.live σ)
    (ad : mask c u ≠ (f B).1) (off : ¬ P.alignedAt σ u)
    (path : Link (cut G v).edge (P.start σ) (f A) (f C) (x p) u) :
    P.port σ u := by
  have a0 : P.start σ u = f A := by
    rcases P.ad_two ad σ with h|h
    · exact h
    rcases path.ends with t|t <;> exact nomatch P.chart.separate (h.symm.trans t)
  obtain ⟨r,t⟩ := P.a_first hs a0 path
  have u0 : ¬ stamp (P.history σ u) 0 := by simp [stamp,r]
  exact ⟨u0,by simp [stamp,t],byContradiction fun no => off (iff_of_false u0 no)⟩

theorem Setup.cross_mask_clash (P : Setup G v x l f c) (hs : P.live σ)
    (uz : (cut G v).edge u z) (ad : mask c u ≠ (f B).1)
    (au : P.start σ u = f A) (bz : P.start σ z = f B)
    (path : Link (cut G v).edge (P.start σ) (f A) (f C) (x p) u)
    (hu : dimAt (stamp (P.history σ u))) (hz : dimAt (stamp (P.history σ z))) :
    False := by
  obtain ⟨mu,mz⟩ := P.finite.2 _ _ uz
  obtain ⟨u0,u1⟩ := P.a_first hs au path
  have u2 := a_second (P.ad_clock hs ad mu).1 (by simp [stamp,u0]) (by simp [stamp,u1]) hu
  have z0 := P.chart.separate ((P.history_ink hs 0 (by decide) z).trans bz)
  have zz := P.open_time hs mz
  have z2 := b_second zz z0 (fun h => P.hist_ne hs uz 2 (u2.trans h.symm))
  exact hz.elim (zz.gap 2 (by decide) z2).1 (zz.gap 2 (by decide) z2).2

theorem low_no_c {u z : Time → Ink}
    (oz : OpenTime z) (ne : ∀ t, u t ≠ z t)
    (seam : (z 0 = B ∧ stamp z 8) ∨ (z 0 = C ∧ stamp z 9))
    (u1 : u 1 = A) (u6 : u 6 = A) (z5 : z 5 = C) : False := by
  have z3 : stamp z 3 := ((oz.marks 3 (by decide)).1).mp z5
  rcases seam with ⟨_,z8⟩|⟨c,_⟩
  · have z4 := (oz.gap 3 (by decide) z3).1
    have z5 := (oz.gap 3 (by decide) z3).2
    have z6 : ¬ stamp z 6 := fun h => (oz.gap 6 (by decide) h).2 z8
    have c6 : z 6 ≠ C := fun g => z4 (((oz.marks 4 (by decide)).1).mp g)
    have b6 : z 6 ≠ B := fun g => z5 ((oz 5 (by decide)).1.mp g)
    have a6 : z 6 ≠ A := fun g => ne 6 (u6.trans g.symm)
    unfold stamp at z6
    cases h : z 6 <;> grind only
  have a1 : z 1 ≠ A := fun k => ne 1 (u1.trans k.symm)
  have b1 : z 1 ≠ B := fun k => nomatch c.symm.trans ((oz 0 (by decide)).1.mp k)
  have c1 : z 1 ≠ C := fun k => nomatch c.symm.trans ((oz 0 (by decide)).2.mp k)
  have n1 : ¬ stamp z 1 := fun k => (oz.gap 1 (by decide) k).2 z3
  unfold stamp at n1
  cases h : z 1 <;> grind only

/-! 分组为 AD 的异侧第三点必须露在对边表上。 -/

theorem Setup.low_out (P : Setup G v x l f c)
    (hs : P.live σ) (go : P.out σ i ≠ σ i) (mi : u ∈ l)
    (first : P.history σ u 1 = A) (u5 : P.history σ u 5 = A)
    (u6 : P.history σ u 6 = A)
    (path : Link (cut G v).edge (P.half σ) (f A) (f C) (x p) u) :
    P.outNeighbor i u := by
  have au : P.half σ u = f A := (P.five_color_at hs mi).symm.trans (congrArg f u5)
  cases path with
  | start => exact ⟨_,P.wheel.edge p,P.rim_outside i _⟩
  | @step w _ prev e _ =>
    have wu := Reduction.undirect e
    refine ⟨w,(cut G v).symm wu,?_⟩
    intro inside
    have mw := (P.finite.2 _ _ wu).1
    have cw := prev.ends.resolve_left (fun t => (P.half_valid hs).1 _ _ wu (t.trans au.symm))
    have w5 := P.chart.separate ((P.five_color_at hs mw).trans cw)
    exact low_no_c (P.open_time hs mw) (P.time_ne hs ((cut G v).symm wu))
      (P.seam_ends hs inside go mw) first u6 w5

theorem Setup.low_port (P : Setup G v x l f c)
    (hs : P.live σ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (go : P.out σ i ≠ σ i)
    (ad : mask c u ≠ (f B).1) (off : ¬ P.alignedAt σ u)
    (uy : (cut G v).edge u y) (uz : (cut G v).edge u z)
    (my : P.owner y = some i) (mz : P.owner z = some i)
    (path : Link (cut G v).edge (P.start σ) (f A) (f C) (x p) y)
    (half : runHit G v x f (P.half σ) 0 u)
    (z5 : P.history σ z 5 = B)
    (low : ¬ dimAt (stamp (P.history σ u))) :
    ∃ d, P.gateAt fs i u d ∧ P.port σ u := by
  obtain ⟨mu,mz'⟩ := P.finite.2 _ _ uz
  have oz := P.open_time hs mz'
  have ou := P.open_time hs mu
  have pulse := (P.mid_pulse hs _).mpr half
  have z4 : stamp (P.history σ z) 4 := (oz 4 (by decide)).1.mp z5
  have z6 := (oz.gap 4 (by decide) z4).2
  have z7 := (end_gap oz (P.seam_ends hs mz go mz')).1
  have z5' := (oz.gap 4 (by decide) z4).1
  have pair : P.history σ u 5 = A ∧ P.history σ u 6 = A :=
    pulse.resolve_right (fun h => low (.inl (((ou.marks 3 (by decide)).1).mp h.1)))
  have u5 : ¬ stamp (P.history σ u) 5 := by simp [stamp,pair.1]
  have u6 : ¬ stamp (P.history σ u) 6 := by simp [stamp,pair.2]
  have cv := open_cover ou oz (P.time_ne hs uz) 5 (by decide)
  change (stamp (P.history σ u) 5 ∨ stamp (P.history σ u) 6 ∨ stamp (P.history σ u) 7) ∨
    stamp (P.history σ z) 5 ∨ stamp (P.history σ z) 6 ∨ stamp (P.history σ z) 7 at cv
  have mark : stamp (P.history σ u) 7 := by grind only
  have a0 := (P.ad_two ad σ).resolve_right (fun d =>
    off (iff_of_true ((P.initial_d hs).mpr d) mark))
  have way := path.step (.inr uy) (Or.inl a0)
  have next := P.low_out hs go mu (P.a_first hs a0 way).2 pair.1 pair.2 half
  obtain ⟨w,gate⟩ := P.contact_gate surface links (fun h => ad (P.owner_tag h).1) next my uy
  exact ⟨w,gate,P.a_port hs ad off way⟩

/-! 分组为 BC 的异侧第三点不能改成仍连向 p 的 A。
因此，除非图中存在三角形边界不能消去的闭走法，异侧入口必出现。 -/

def Setup.hasPort (P : Setup G v x l f c) (fs : List (Ten.Face V))
    (σ : Bits G v x l c) (i : K G v x l c) :=
  ∃ a b, P.gateAt fs i a b ∧ P.port σ a

theorem Setup.high_port (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (ad : mask c u ≠ (f B).1) (off : ¬ P.alignedAt σ u)
    (uy : (cut G v).edge u y) (uz : (cut G v).edge u z)
    (my : P.owner y = some i) (mz : P.owner z = some i)
    (path : Link (cut G v).edge (P.start σ) (f A) (f C) (x p) y)
    (bz : P.start σ z = f B)
    (hu : dimAt (stamp (P.history σ u))) (hz : dimAt (stamp (P.history σ z)))
    (tu : tag (cut G v).edge (lanePin x l) c u = some j)
    (grad : Integrates (cut G v).edge (P.throat i j)) :
    P.hasPort fs σ i := by
  have hs := all σ
  have d := (P.ad_two ad σ).resolve_left (fun old =>
    P.cross_mask_clash hs uz ad old bz (path.step (.inr uy) (.inl old)) hu hz)
  apply byContradiction
  intro no
  have keep := P.protect_ac surface links ad tu grad d uy my path (by
    intro a b gate ta way
    have aa : mask c a ≠ (f B).1 := fun k => ad ((P.tag_mask tu ta).trans k)
    have anti : ¬ P.alignedAt σ a := fun k => off (P.ad_sync hs aa k (P.tag_walk ta tu))
    exact no ⟨a,b,gate,P.a_port hs aa anti way⟩)
  have ht := all (toggleAt j σ)
  have au := (P.ad_two ad (toggleAt j σ)).resolve_right
    (fun h => (P.flip_at_tag σ j u).mpr tu (d.trans h.symm))
  have eq : P.start σ z = P.start (toggleAt j σ) z :=
    byContradiction fun k => ad ((P.tag_mask tu ((P.flip_at_tag σ j z).mp k)).trans (P.owner_tag mz).1)
  obtain ⟨mu,mz'⟩ := P.finite.2 _ _ uz
  exact P.cross_mask_clash ht uz ad au (eq.symm.trans bz) (keep.step (.inr uy) (.inl au))
    ((P.same_dim hs ht mu).mp hu) ((P.same_dim hs ht mz').mp hz)

theorem Setup.port_or_hole (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (go : P.out σ i ≠ σ i)
    (nz : P.innerSum fs σ i true ≠ 0) :
    P.hasPort fs σ i ∨
      ∃ u j, mask c u ≠ (f B).1 ∧ tag (cut G v).edge (lanePin x l) c u = some j ∧
        ¬ Integrates (cut G v).edge (P.throat i j) := by
  have hs := all σ
  obtain ⟨a,es,loop,_,pos,_⟩ := P.nonzero_coil hs surface go nz
  obtain ⟨z,hz,⟨y,_,zy,hy⟩,w,_,zw,hw⟩ :=
    P.through_level hs surface go loop (by omega) 8 (by decide) (by decide)
  obtain ⟨bz,_,_,path,_⟩ := P.start_arms hs surface go zy zw (.inr hz) (.inr hy) (.inr hw)
  obtain ⟨_,z5,_,_⟩ := P.split_seven_nine hs surface go zy zw hy hz hw
  obtain ⟨u,off,out,uz,_,yu⟩ := P.inner_triangle surface zy
  have uy := (cut G v).symm yu
  obtain ⟨mu,mz⟩ := P.finite.2 _ _ uz
  have ad : mask c u ≠ (f B).1 := fun h => out (P.owners_along zy.1 ((cut G v).symm uz) h)
  have zB := P.chart.separate ((P.five_color_at hs mz).trans z5)
  by_cases hu : dimAt (stamp (P.history σ u))
  · have zH : dimAt (stamp (P.history σ z)) := .inr ((P.open_time hs mz 4 (by decide)).1.mp zB)
    have tu : tag (cut G v).edge (lanePin x l) c u ≠ none := by
      intro pin
      have region := P.inner_region all surface go nz zy.1
      exact off ((P.side_locked hs ad mu pin).mpr (region.step (.inr uz) (.inl ad)))
    obtain ⟨j,tj⟩ := Option.ne_none_iff_exists'.mp tu
    by_cases eq : Integrates (cut G v).edge (P.throat i j)
    · exact .inl (P.high_port all surface links ad off uy uz zy.2.1 zy.1 path bz hu zH tj eq)
    exact .inr ⟨u,j,ad,tj,eq⟩
  obtain ⟨d,_,on',_,dz,yd,_⟩ := P.reset_coil hs surface zy
  have key : selected (P.coilLevel σ z) (P.coilLevel σ y) := .inr ⟨hz,.inl hy⟩
  have pair := (P.record_key hs surface go zy key dz yd).1 on'
  have hit := ((P.record_key hs surface go zy key uz yu).2 pair).mpr off
  obtain ⟨b,gate,ok⟩ := P.low_port hs surface links go ad off uy uz zy.2.1 zy.1 path hit zB hu
  exact .inl ⟨u,b,gate,ok⟩

/-! 整数内项的其余四个单位不能用四次出现完成。
没有三角形填充时，给出阻碍这一步的实际闭走法。 -/

theorem Setup.rest_even (P : Setup G v x l f c)
    (hs : P.live σ) (ht : P.live τ) (surface : Surface (cut G v).edge x fs)
    (i : K G v x l c) : ∃ k : Int, P.rest fs σ τ i = 2 * k := by
  let m (a : V) := unitOf (¬ P.sharedAD σ τ a ∧ stamp (P.history σ a) 0)
  have step {a b} (db : P.collar i a b) : unitOf (¬ P.sharedAD σ τ a) = m a + m b := by
    have h := Ten.zero_edge (P.collar_pair hs db) (P.collar_avoid hs db)
      (P.collar_avoid hs (P.collar_symm db))
    have d := (P.collar_pair hs db).1 0
    have e := P.shared_iff hs ht db
    unfold m unitOf
    grind only
  have sum (L : List (Edge V)) (sub : L ⊆ fs.flatMap (P.collarAt i)) :
      lineSum (fun a _ => unitOf (¬ P.sharedAD σ τ a)) L =
      2 * lineSum (fun a _ => m a) L + lineSum (fun a b => m b - m a) L := by
    induction L with
    | nil => simp [lineSum]
    | cons e L ih =>
      obtain ⟨a,b⟩ := e
      have h := step (P.mem_collar surface (u := a) (z := b) (sub List.mem_cons_self))
      have r := ih (fun _ t => sub (List.mem_cons_of_mem _ t))
      simp only [line_cons]
      omega
  have h := sum _ (fun _ t => t)
  rw [P.collar_gradient hs surface i m,Int.add_zero] at h
  exact ⟨_,h⟩

theorem Setup.rest_or_period (P : Setup G v x l f c)
    (all : ∀ ξ, P.live ξ) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs)
    (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.innerSum fs σ i true ≠ 0) :
    4 * (P.innerSum fs σ i true).natAbs + 2 ≤ P.rest fs σ τ i ∨
    ∃ u j a es, mask c u ≠ (f B).1 ∧ tag (cut G v).edge (lanePin x l) c u = some j ∧
      Travel (cut G v).edge a a es ∧ (es.map Prod.fst).Nodup ∧
      0 < lineSum (P.throat i j) es := by
  rcases P.port_or_hole all surface links go nz with ⟨a,b,gate,hit⟩|⟨u,j,ad,tj,fail⟩
  · have h := P.port_strict (all σ) (all τ) surface go go' same same' diff nz gate hit
    obtain ⟨k,w⟩ := P.rest_even (all σ) (all τ) surface i
    omega
  right
  have skew : ∀ a b, P.throat i j a b = -P.throat i j b a := by
    intro a b
    unfold Setup.throat
    omega
  have sym : ∀ a b, (cut G v).edge a b → (cut G v).edge b a := fun _ _ => (cut G v).symm
  rw [potential_iff sym skew] at fail
  obtain ⟨a,h⟩ := not_forall.mp fail
  obtain ⟨es,h⟩ := not_forall.mp h
  obtain ⟨t,pos⟩ := not_imp.mp h
  have gain : ∃ path, Travel (cut G v).edge a a path ∧ 0 < lineSum (P.throat i j) path := by
    obtain ⟨ts,k,eq⟩ := t.reverse sym skew
    by_cases above : 0 < lineSum (P.throat i j) es
    · exact ⟨_,t,above⟩
    exact ⟨_,k,by omega⟩
  obtain ⟨_,walk,inc⟩ := gain
  obtain ⟨b,r,h,nodup,hot⟩ := walk.positive_simple inc
  exact ⟨u,j,b,r,ad,tj,h,nodup,hot⟩

theorem Setup.rest_strict (P : Setup G v x l f c) (all : ∀ ξ, P.live ξ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (fill : TriangleSpan (cut G v).edge) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.innerSum fs σ i true ≠ 0) :
    4 * (P.innerSum fs σ i true).natAbs + 2 ≤ P.rest fs σ τ i := by
  rcases P.port_or_hole all surface links go nz with ⟨a,b,gate,hit⟩|⟨u,j,ad,tj,fail⟩
  · have := P.port_strict (all σ) (all τ) surface go go' same same' diff nz gate hit
    obtain ⟨k,w⟩ := P.rest_even (all σ) (all τ) surface i
    omega
  exact (fail (P.throat_exact fill ad tj i)).elim

theorem Setup.inner_pair_eighteen (P : Setup G v x l f c) (all : ∀ ξ, P.live ξ)
    (surface : Surface (cut G v).edge x fs) (links : ConnectedLinks (cut G v).edge fs)
    (fill : TriangleSpan (cut G v).edge) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (nz : P.innerSum fs σ i true ≠ 0) :
    16 * (P.innerSum fs σ i true).natAbs + 2 ≤ (fs.flatMap (P.collarAt i)).length := by
  have h := P.rest_strict all surface links fill go go' same same' diff nz
  unfold Setup.rest at h
  have := P.fan_total all surface go go' same same' diff
  omega

end Xinghan.Joint
