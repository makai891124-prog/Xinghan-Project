import TwelveRoot

/-! 比较同一条交界边的两个端点在第五时刻是否换色。 -/
namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut DoubleUse)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Shadow.Seat
open Xinghan.Kempe (Walk Link Color Two)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Ten (stamp Time)
variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b y z u w : V}
  {σ τ : Bits G v x l c} {i j : K G v x l c}
  {fs : List (Ten.Face V)}

open Xinghan.ReturnOrder (Frozen)
variable {ρ : Bits G v x l c}

theorem Setup.level_A (P : Setup G v x l f c) (hs : P.live σ) (m : y ∈ l)
    (h : P.coilLevel σ y = 1 ∨ P.coilLevel σ y = 6) :
    P.half σ y = f A ∧ mask (P.half σ) y ≠ (f B).1 := by
  have oy := P.open_time hs m
  have mark : stamp (P.history σ y) 2 ∧ ¬ stamp (P.history σ y) 5 := by
    unfold Setup.coilLevel innerLevel evenLevel oddLevel at h
    grind only
  have gaps := oy.gap 2 (by decide) mark.1
  have ad := not_or.mpr gaps
  have a5 : P.history σ y 5 = A := (open_a oy 3 (by decide)).mpr
    (not_or.mpr ⟨gaps.1,not_or.mpr ⟨gaps.2,mark.2⟩⟩)
  exact ⟨(P.five_color_at hs m).symm.trans (congrArg f a5),mt (P.fifth_bc hs m).mp ad⟩

theorem Setup.level_D (P : Setup G v x l f c) (hs : P.live σ) (m : y ∈ l)
    (h : P.coilLevel σ y = 2 ∨ P.coilLevel σ y = 7) :
    P.half σ y = f D ∧ mask (P.half σ) y ≠ (f B).1 ∧
      ¬ runHit G v x f (P.start σ) 4 y := by
  have oy := P.open_time hs m
  have mark : ¬ stamp (P.history σ y) 2 ∧ stamp (P.history σ y) 5 := by
    unfold Setup.coilLevel innerLevel evenLevel oddLevel at h
    grind only
  have ad : ¬ (stamp (P.history σ y) 3 ∨ stamp (P.history σ y) 4) :=
    not_or.mpr ⟨fun h => (oy.gap 3 (by decide) h).2 mark.2,
      fun h => (oy.gap 4 (by decide) h).1 mark.2⟩
  exact ⟨(P.five_color_at hs m).symm.trans (congrArg f mark.2),
    mt (P.fifth_bc hs m).mp ad,mt (P.hit_four_D hs m mark.2).mp mark.1⟩

theorem Setup.stable_AD (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (e : (cut G v).edge y z) (py : mask (P.half σ) y ≠ (f B).1)
    (pz : mask (P.half σ) z ≠ (f B).1) :
    P.half σ y = P.half τ y ↔ P.half σ z = P.half τ z := by
  have h : difference (P.half σ) (P.half τ) y = difference (P.half σ) (P.half τ) z :=
    difference_edge (P.half_valid hs).1 (P.half_valid ht).1 (P.half_mask ht hs)
      ⟨e,(Bool.eq_not_of_ne py).trans (Bool.eq_not_of_ne pz).symm⟩
  have test (u : V) : P.half σ u = P.half τ u ↔ difference (P.half σ) (P.half τ) u = false := by
    constructor
    · intro e; simp [difference,e]
    · intro k
      apply Prod.ext (congrFun (P.half_mask hs ht) u)
      simpa [difference] using k
  rw [test y,test z,h]

theorem Setup.stable_56 (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (e : P.innerStep fs σ i y z) (hy : P.coilLevel σ y = 5) (hz : P.coilLevel σ z = 6) :
    P.half σ z = P.half τ z := by
  obtain ⟨_,_,_,_,yz,_⟩ := P.inner_triangle surface e
  have m := (P.finite.2 _ _ yz).2
  have hz' := (P.reverse_switch hs ht surface go go' same same' diff e hy hz).2.2.1
  exact (P.level_A hs m (.inr hz)).1.trans (P.level_A ht m (.inl hz')).1.symm

theorem Setup.stable_01 (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (same : Frozen P.bc ρ σ) (same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (e : P.innerStep fs σ i y z) (hy : P.coilLevel σ y = 0) (hz : P.coilLevel σ z = 1) :
    P.half σ z = P.half τ z := by
  obtain ⟨_,_,_,_,yz,_⟩ := P.inner_triangle surface e
  have m := (P.finite.2 _ _ yz).2
  have hz' := (P.phase_switch hs ht surface go go' same same' diff e hy hz).2.2.1
  exact (P.level_A hs m (.inl hz)).1.trans (P.level_A ht m (.inr hz')).1.symm

theorem Setup.stable_67 (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (_go : P.out σ i ≠ σ i) (_go' : P.out τ i ≠ τ i)
    (_same : Frozen P.bc ρ σ) (_same' : Frozen P.bc ρ τ) (_diff : σ i ≠ τ i)
    (e : P.innerStep fs σ i y z) (hy : P.coilLevel σ y = 6) (hz : P.coilLevel σ z = 7) :
    P.half σ y = P.half τ y ↔ P.half σ z = P.half τ z := by
  obtain ⟨_,_,_,_,yz,_⟩ := P.inner_triangle surface e
  obtain ⟨my,mz⟩ := P.finite.2 _ _ yz
  exact P.stable_AD hs ht yz (P.level_A hs my (.inr hy)).2 (P.level_D hs mz (.inr hz)).2.1

theorem Setup.stable_12 (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (_go : P.out σ i ≠ σ i) (_go' : P.out τ i ≠ τ i)
    (_same : Frozen P.bc ρ σ) (_same' : Frozen P.bc ρ τ) (_diff : σ i ≠ τ i)
    (e : P.innerStep fs σ i y z) (hy : P.coilLevel σ y = 1) (hz : P.coilLevel σ z = 2) :
    P.half σ y = P.half τ y ↔ P.half σ z = P.half τ z := by
  obtain ⟨_,_,_,_,yz,_⟩ := P.inner_triangle surface e
  obtain ⟨my,mz⟩ := P.finite.2 _ _ yz
  exact P.stable_AD hs ht yz (P.level_A hs my (.inl hy)).2 (P.level_D hs mz (.inl hz)).2.1

/-- 单独一条 7→8 边已足够。无需再选第九级的邻点。 -/
theorem Setup.stable_78 (P : Setup G v x l f c) (hs : P.live σ) (ht : P.live τ)
    (surface : Surface (cut G v).edge x fs) (go : P.out σ i ≠ σ i) (go' : P.out τ i ≠ τ i)
    (_same : Frozen P.bc ρ σ) (_same' : Frozen P.bc ρ τ) (diff : σ i ≠ τ i)
    (e : P.innerStep fs σ i y z) (hy : P.coilLevel σ y = 7) (hz : P.coilLevel σ z = 8) :
    P.half σ y = P.half τ y ↔ P.half σ z = P.half τ z := by
  obtain ⟨_,_,_,_,yz,_⟩ := P.inner_triangle surface e
  obtain ⟨my,mz⟩ := P.finite.2 _ _ yz
  obtain ⟨yd,ad,miss⟩ := P.level_D hs my (.inr hy)
  have key : selected (P.coilLevel σ z) (P.coilLevel σ y) := .inr ⟨hz,.inl hy⟩
  have lock := (P.forced_middle hs surface go (P.step_back e) key).1
  have zb := (P.cut_color hs lock).resolve_right
    (fun d => (P.half_valid hs).1 _ _ yz (yd.trans d.symm))
  have z0 : P.history σ z 0 = B := by
    unfold Setup.coilLevel innerLevel oddLevel at hz
    grind only
  have y0 := ((P.seam_ends hs e.1 go my).resolve_left
    (fun k => P.hist_ne hs yz 0 (k.1.trans z0.symm))).1
  have ne {u} (m : P.owner u = some i) : P.history σ u 0 ≠ P.history τ u 0 :=
    fun eq => diff ((P.bit_eq (P.owner_tag m).2).mp
      ((P.history_ink hs 0 (by decide) u).symm.trans ((congrArg f eq).trans
        (P.history_ink ht 0 (by decide) u))))
  obtain ⟨ty,y8⟩ := (P.seam_ends ht e.1 go' my).resolve_right
    (fun h => ne e.1 (y0.trans h.1.symm))
  obtain ⟨tz,z9⟩ := (P.seam_ends ht e.2.1 go' mz).resolve_left
    (fun h => ne e.2.1 (z0.trans h.1.symm))
  have bc : mask (P.half σ) z = (f B).1 := congrArg Prod.fst zb
  rw [P.half_mask hs ht] at ad bc
  rcases P.quiet_swap ht yz ty y8 tz z9 ad bc (mt (P.half_hit ht hs my).mp miss)
    with ⟨d,b,_⟩|⟨a,k,_⟩
  · exact iff_of_true (yd.trans d.symm) (zb.trans b.symm)
  · exact iff_of_false (fun h => nomatch P.chart.separate (yd.symm.trans (h.trans a)))
      (fun h => nomatch P.chart.separate (zb.symm.trans (h.trans k)))

end Xinghan.Joint
