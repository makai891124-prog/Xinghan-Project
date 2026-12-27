import TwelveRoot

/-! 第二、三层的转移。第三层若改色，必接半程 s 根。 -/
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
open Xinghan.Ten (stamp Time Clock Avoid Face Edge)
open Xinghan.ReturnOrder (Frozen)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e u z w y : V}
  {P : Setup G v x l f c} {σ τ ρ : Bits G v x l c} {i : K G v x l c}
  {fs : List (Ten.Face V)}

open Xinghan.Shadow.Seat
open Xinghan.Kempe (Link)

theorem Setup.read_23 (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (diff : σ i ≠ τ i) (e : P.innerStep fs σ i y z)
    (h2 : P.coilLevel σ y = 2) (h3 : P.coilLevel σ z = 3) :
    P.half σ y = f D ∧ P.half σ z = f B ∧
    P.history τ y 0 = C ∧ stamp (P.history τ y) 9 ∧
    P.history τ z 0 = B ∧ stamp (P.history τ z) 8 ∧
    (P.half σ y = P.half τ y → P.coilLevel τ y = 7) ∧
    (P.half σ z ≠ P.half τ z → P.coilLevel τ z = 0 ∧
      Link (cut G v).edge (P.half τ) (f A) (f C) (x s) z) := by
  obtain ⟨_,_,_,_,yz,_⟩ := P.inner_triangle surface e
  obtain ⟨my,mz⟩ := P.finite.2 _ _ yz
  have lock := (P.forced_middle hs surface go e (.inl ⟨h2,h3⟩)).2.1
  have yB : P.history σ y 0 = B := by
    unfold Setup.coilLevel innerLevel oddLevel at h2
    split at h2
    · assumption
    grind only
  have zC := ((P.seam_ends hs e.2.1 go mz).resolve_left
    (fun h => P.hist_ne hs yz 0 (yB.trans h.1.symm))).1
  simp [Setup.coilLevel,innerLevel,yB,evenLevel] at h2
  have y5 : stamp (P.history σ y) 5 := by grind only
  have yd : P.half σ y = f D := (P.five_color_at hs my).symm.trans (congrArg f y5)
  have zb := (P.cut_color hs lock).resolve_right (fun d => P.hist_ne hs yz 5
    (P.chart.separate ((congrArg f y5).trans ((P.five_color_at hs mz).trans d).symm)))
  have ne {u} (m : P.owner u = some i) : P.history σ u 0 ≠ P.history τ u 0 :=
    fun h => diff ((P.bit_eq (P.owner_tag m).2).mp ((P.history_ink hs 0 (by decide) u).symm.trans
      ((congrArg f h).trans (P.history_ink ht 0 (by decide) u))))
  obtain ⟨y0,y9⟩ := (P.seam_ends ht e.1 go' my).resolve_left (fun h => ne e.1 (yB.trans h.1.symm))
  obtain ⟨z0,z8⟩ := (P.seam_ends ht e.2.1 go' mz).resolve_right (fun h => ne e.2.1 (zC.trans h.1.symm))
  refine ⟨yd,zb,y0,y9,z0,z8,?_,?_⟩
  · intro st
    have y5' : stamp (P.history τ y) 5 := P.chart.separate ((P.five_color_at ht my).trans (st.symm.trans yd))
    have y2' : ¬ stamp (P.history τ y) 2 := by
      intro h
      have := (P.hit_four_D hs my y5).mp ((P.half_hit ht hs my).mp ((P.hit_four_D ht my y5').mpr h))
      grind only
    simp [Setup.coilLevel,innerLevel,oddLevel,y0,y5',y2']
  intro change
  have bc : mask (P.half τ) z = (f B).1 := by
    rw [P.half_mask ht hs]
    exact congrArg Prod.fst zb
  have oz := P.open_time ht mz
  have z3 := ((P.fifth_bc ht mz).mp bc).resolve_right (fun h =>
    change (zb.trans ((P.five_color_at ht mz).symm.trans
      (congrArg f ((oz.marks 3 (by decide)).2.mpr h))).symm))
  have c5 : P.history τ z 5 = C := (oz.marks 3 (by decide)).1.mpr z3
  have not6 : ¬ stamp (P.history τ z) 6 := fun h => (oz.gap 6 (by decide) h).2 z8
  refine ⟨by simp [Setup.coilLevel,innerLevel,evenLevel,z0,z3],?_⟩
  refine P.middle_other ht mz (.inr ((P.five_color_at ht mz).symm.trans (congrArg f c5))) ?_
  intro hit
  rcases (P.mid_pulse ht z).mpr hit with ⟨a,_⟩|⟨_,d⟩
  · exact nomatch c5.symm.trans a
  · exact not6 d

theorem Setup.changed_three (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (diff : σ i ≠ τ i) (e : P.innerStep fs σ i y z)
    (h2 : P.coilLevel σ y = 2) (h3 : P.coilLevel σ z = 3)
    (change : P.half σ z ≠ P.half τ z) :
    Link (cut G v).edge (P.half τ) (f A) (f C) (x s) z :=
  ((P.read_23 hs ht surface go go' diff e h2 h3).2.2.2.2.2.2.2 change).2

theorem Setup.stable_23_or_output (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i) (e : P.innerStep fs σ i y z)
    (h2 : P.coilLevel σ y = 2) (h3 : P.coilLevel σ z = 3)
    (stable : P.half σ y = P.half τ y) :
    P.half σ z = P.half τ z ∨ ∃ k, k ∉ P.bc ∧ P.out σ k ≠ P.out τ k := by
  apply or_iff_not_imp_left.mpr
  intro ch
  obtain ⟨_,_,y0,y9,z0,z8,fy,fz⟩ := P.read_23 hs ht surface go go' diff e h2 h3
  obtain ⟨u,off,ou,uy,yz,zu⟩ := P.inner_triangle surface e
  have ad : mask c u ≠ (f B).1 := fun h => ou (P.owners_along e.2.1 zu h)
  obtain ⟨mu,my⟩ := P.finite.2 _ _ uy
  have mz := (P.finite.2 _ _ zu).1
  have on' : P.alignedAt τ u := by
    apply byContradiction
    intro n
    obtain ⟨cu,au⟩ := P.ad_clock ht ad mu
    have jump := level_balance cu au n (P.open_time ht mz) (P.open_time ht my)
      (P.time_ne ht ((cut G v).symm zu)) (P.time_ne ht uy) (P.time_ne ht ((cut G v).symm yz))
      z0 z8 y0 y9
    have y7 := fy stable
    have z' := (fz ch).1
    unfold Setup.coilLevel at y7 z'
    omega
  obtain ⟨k,m,_,ne⟩ := P.shift_output hs ht same same' ad mu off on'
  exact ⟨k,m,ne⟩

theorem Setup.changed_two (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (diff : σ i ≠ τ i) (e : P.innerStep fs σ i y z)
    (h2 : P.coilLevel σ y = 2) (h3 : P.coilLevel σ z = 3)
    (change : P.half σ y ≠ P.half τ y) :
    Link (cut G v).edge (P.half τ) (f A) (f C) (x s) y := by
  obtain ⟨yd,zb,_,y9,_,z8,_⟩ := P.read_23 hs ht surface go go' diff e h2 h3
  obtain ⟨_,_,_,_,yz,_⟩ := P.inner_triangle surface e
  obtain ⟨my,mz⟩ := P.finite.2 _ _ yz
  have ad : mask (P.half τ) y ≠ (f B).1 := by
    rw [P.half_mask ht hs]
    intro m
    rcases Fixed.two_in_one_bit (f B) (f C) (P.half σ y) (fun h => nomatch P.chart.separate h)
      P.pair m with k|k <;> exact nomatch P.chart.separate (yd.symm.trans k)
  have bc : mask (P.half τ) z = (f B).1 := by
    rw [P.half_mask ht hs]
    exact congrArg Prod.fst zb
  have oy := P.open_time ht my
  have oz := P.open_time ht mz
  have y34 := mt (P.fifth_bc ht my).mpr ad
  have y5 : ¬ stamp (P.history τ y) 5 := fun h =>
    change (yd.trans ((P.five_color_at ht my).symm.trans (congrArg f h)).symm)
  have a5 := (open_a oy 3 (by decide)).mpr (not_or.mpr
    ⟨(not_or.mp y34).1,not_or.mpr ⟨(not_or.mp y34).2,y5⟩⟩)
  have z5 : ¬ stamp (P.history τ z) 5 := by
    rcases (P.fifth_bc ht mz).mp bc with h|h
    · exact (oz.gap 3 (by decide) h).2
    · exact (oz.gap 4 (by decide) h).1
  have z6 : ¬ stamp (P.history τ z) 6 := fun h => (oz.gap 6 (by decide) h).2 z8
  have z7 : ¬ stamp (P.history τ z) 7 := fun h => (oz.gap 7 (by decide) h).1 z8
  have y7 : ¬ stamp (P.history τ y) 7 := fun h => (oy.gap 7 (by decide) h).2 y9
  have y6 : stamp (P.history τ y) 6 :=
    (((open_cover oy oz (P.time_ne ht yz) 5 (by decide)).resolve_right
      (not_or.mpr ⟨z5,not_or.mpr ⟨z6,z7⟩⟩)).resolve_left y5).resolve_right y7
  refine P.middle_other ht my (.inl ((P.five_color_at ht my).symm.trans (congrArg f a5))) ?_
  intro hit
  rcases (P.mid_pulse ht y).mpr hit with ⟨_,a⟩|⟨h,_⟩
  · exact nomatch a.symm.trans y6
  · exact nomatch a5.symm.trans h

end Xinghan.Joint
