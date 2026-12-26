import ElevenRoadRead

/-!
# 固定割点的两行时间约束
-/

namespace Xinghan.Joint

open Classical
open Xinghan.Reduction (Graph cut)
open Xinghan.Shadow (Seat Ink)
open Xinghan.Shadow.Ink
open Xinghan.Kempe (Color Two Link Walk)
open Xinghan.BitFiber
open Xinghan.Fixed (lanePin runHit Good)
open Xinghan.Twin (K)
open Xinghan.Flux (Surface)
open Xinghan.Shadow.Seat

variable {V : Type} {G : Graph V} {v : V} {x : Seat → V} {l : List V}
  {f : Ink → Color} {c : V → Color} {a b d e u y z w : V}
  {P : Setup G v x l f c} {σ τ ρ : Bits G v x l c} {i : K G v x l c}
  {fs : List (Ten.Face V)}


open Xinghan.Ten (stamp recent)

theorem Setup.fan_five (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (op : P.opposed fs σ i)
    (nz : P.net fs σ i ≠ 0) (small : (fs.flatMap (P.collarAt i)).length ≤ 8)
    (h : P.Narrow fs σ i b d z w y u) :
    ¬ stamp (P.history σ y) 5 := by
  have go : P.out σ i ≠ σ i := fun stay => nz (P.net_zero fs stay)
  obtain ⟨bd,off⟩ := P.opposed_gate hs surface op h.gate
  have b3 := h.event.2.2.2
  have b7 : stamp (P.history σ b) 7 := byContradiction fun n => off
    (iff_of_false ((P.opening hs bd).1.mp h.lost.1).1 n)
  have bc := P.collar_clock hs bd
  have b6 : P.history σ b 6 = A := not_not.mp (mt (bc.notA 4).mpr
    (not_or.mpr ⟨(bc.sparse 3 b3).1,not_or.mpr ⟨(bc.sparse 3 b3).2,fun k => (bc.sparse 6 k).1 b7⟩⟩))
  have ad {a} (e : (cut G v).edge b a) (m : P.owner a = some i) (ca : P.start σ a = f B) :
      stamp (P.history σ a) 5 := by
    have ma := (P.finite.2 _ _ e).2
    have a0 : P.history σ a 0 = B :=
      P.chart.separate ((P.history_ink hs 0 (by decide) a).trans ca)
    have a8 := ((P.seam_ends hs m go ma).resolve_right (fun k => nomatch a0.symm.trans k.1)).2
    have ac := P.open_time hs ma
    have a1 : ¬ stamp (P.history σ a) 1 := fun q => nomatch
      ((ac 0 (by decide)).2.mpr a0).symm.trans q
    have a2 : stamp (P.history σ a) 2 := by
      apply byContradiction
      intro n
      have ah := (open_a ac 0 (by decide)).mpr
        (not_or.mpr ⟨(fun k => nomatch a0.symm.trans k),not_or.mpr ⟨a1,n⟩⟩)
      have bh : P.history σ b 2 = A := not_not.mp (mt (bc.notA 0).mpr
        (not_or.mpr ⟨((P.opening hs bd).1.mp h.lost.1).1,
          not_or.mpr ⟨((P.opening hs bd).1.mp h.lost.1).2,fun k => (bc.sparse 2 k).1 b3⟩⟩))
      exact P.hist_ne hs e 2 (bh.trans ah.symm)
    apply byContradiction
    intro n
    have aa := (open_a ac 4 (by decide)).mpr
      (not_or.mpr ⟨(ac.gap 2 (by decide) a2).2,not_or.mpr ⟨n,fun k => (ac.gap 6 (by decide) k).2 a8⟩⟩)
    exact P.hist_ne hs e 6 (b6.trans aa.symm)
  obtain ⟨two,one,_⟩ := P.oct_pair hs ht surface links op nz small
  let S := fun a => stamp (P.history σ a) 5 ↔ P.start σ a = f B
  have same : ∀ a c, P.owner a = some i → P.owner c = some i →
      CyclicFace fs a b c → (S a ↔ S c) := by
    intro a f' ma mf face
    have edges : (cut G v).edge a b ∧ (cut G v).edge b f' ∧ (cut G v).edge f' a := by
      rcases face with m|m|m
      · exact surface.1 _ m
      · obtain ⟨e,h,k⟩ := surface.1 _ m; exact ⟨k,e,h⟩
      · obtain ⟨e,h,k⟩ := surface.1 _ m; exact ⟨h,k,e⟩
    obtain ⟨ab,bf,fa⟩ := edges
    have ca := P.start_inside ma σ
    have cf := P.start_inside mf σ
    have ea := ad ((cut G v).symm ab) ma
    have ef := ad bf mf
    have ne : P.start σ f' ≠ P.start σ a := (valid (pin := lanePin x l) P.proper σ).1 _ _ fa
    have sep := P.hist_ne hs fa 5
    unfold S
    unfold stamp at ea ef ⊢
    grind only
  have su : S u := iff_of_true (ad h.steps.2.2.1 h.interior.2.1 h.color.2.2.1) h.color.2.2.1
  have sy := P.fan_partition surface links (fun m => bd.1 (P.owner_tag m).1)
    (P.lostGate σ i) h.lost ((P.lostGate_count fs σ i).trans (by omega)) S same
    h.steps.2.2.1 ((cut G v).symm h.steps.2.1) h.interior.2.1 h.interior.1 su
  exact fun k => nomatch P.chart.separate (h.color.1.symm.trans (sy.mp k))


theorem Setup.pinch_time (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (op : P.opposed fs σ i)
    (nz : P.net fs σ i ≠ 0) (small : (fs.flatMap (P.collarAt i)).length ≤ 8)
    (h : P.Narrow fs σ i b d z w y u) :
    stamp (P.history σ y) 4 ∧ stamp (P.history (toggleAt i σ) y) 3 ∧
      (P.out (toggleAt i σ) i ≠ toggleAt i σ i →
        P.alignedAt (toggleAt i σ) z) := by
  let τ := toggleAt i σ
  obtain ⟨z2,z3,z4,_⟩ := P.shared_after_two hs ht surface links op nz small h
  have y5 := P.fan_five hs ht surface links op nz small h
  obtain ⟨a,gate⟩ := h.other
  obtain ⟨za,off⟩ := P.opposed_gate hs surface op gate
  have bd := (P.opposed_gate hs surface op h.gate).1
  have hits := P.prefix_hits h.prefixPath
  have z7 : stamp (P.history σ z) 7 := byContradiction fun k => off
    (iff_of_false ((P.opening hs za).1.mp hits.1).1 k)
  have zc := P.collar_clock hs za
  have z5 : P.history σ z 5 = A := not_not.mp (mt (zc.notA 3).mpr
    (not_or.mpr ⟨z3,not_or.mpr ⟨z4,fun e => (zc.sparse 5 e).2 z7⟩⟩))
  have m := (P.finite.2 _ _ h.steps.1).2
  have y3 : ¬ stamp (P.history σ y) 3 := fun k =>
    P.hist_ne hs h.steps.2.1 3 (Eq.trans k (Eq.symm h.event.2.2.2))
  have y4 : stamp (P.history σ y) 4 := by
    apply byContradiction
    intro n
    have ya := (open_a (P.open_time hs m) 3 (by decide)).mpr (not_or.mpr ⟨y3,not_or.mpr ⟨n,y5⟩⟩)
    exact P.hist_ne hs h.steps.1 5 (z5.trans ya.symm)
  have b0 : ¬ stamp (P.history τ b) 0 := by
    have mi := P.bc_iff.mpr ⟨y,h.interior.1⟩
    rw [P.initial_d ht,← P.outer_common_color mi σ (fun k => bd.1 (P.owner_tag k).1),← P.initial_d hs]
    exact ((P.opening hs bd).1.mp h.lost.1).1
  have b1 : stamp (P.history τ b) 1 :=
    byContradiction fun off => h.lost.2 ((P.opening ht bd).1.mpr ⟨b0,off⟩)
  have b4 : stamp (P.history τ b) 4 := by
    have mid := (P.mid_bit hs bd).mp (.inl h.event.2.2.2)
    rw [P.half_mask hs ht] at mid
    exact ((P.mid_bit ht bd).mpr mid).resolve_left ((P.collar_clock ht bd).sparse 1 b1).2
  have k := (P.fifth_bc hs m).mpr (.inr y4)
  rw [P.half_mask hs ht,P.fifth_bc ht m] at k
  have new3 := k.resolve_right (fun t => P.hist_ne ht h.steps.2.1 4 (Eq.trans t (Eq.symm b4)))
  refine ⟨y4,new3,fun go => ?_⟩
  have y0 : P.history τ y 0 = B := P.chart.separate
    ((P.history_ink ht 0 (by decide) y).trans h.color.2.1)
  have y8 := ((P.seam_ends ht h.interior.1 go m).resolve_right (fun k => nomatch y0.symm.trans k.1)).2
  have oy := P.open_time ht m
  have gap := oy.gap 3 (by decide) new3
  have y6 := (open_a oy 4 (by decide)).mpr (not_or.mpr
    ⟨gap.1,not_or.mpr ⟨gap.2,fun h => (oy.gap 6 (by decide) h).2 y8⟩⟩)
  have tz := P.collar_clock ht za
  have no7 : ¬ stamp (P.history τ z) 7 := by
    intro q
    have k : ¬ stamp (P.history τ z) 5 := fun h => (tz.sparse 5 h).2 q
    have e : ¬ stamp (P.history τ z) 6 := fun h => (tz.sparse 6 h).1 q
    have z6 : P.history τ z 6 = A := not_not.mp (mt (tz.notA 4).mpr
      (not_or.mpr ⟨(tz.sparse 2 z2).2,not_or.mpr ⟨k,e⟩⟩))
    exact P.hist_ne ht h.steps.1 6 (z6.trans y6.symm)
  exact iff_of_false ((P.opening ht za).1.mp hits.2).1 no7


/-- 若原表全异侧且净量非零，翻后非零只能是混合表。 -/
theorem Setup.oct_mixed_next (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (op : P.opposed fs σ i)
    (nz : P.net fs σ i ≠ 0) (small : (fs.flatMap (P.collarAt i)).length ≤ 8)
    (other : P.net fs (toggleAt i σ) i ≠ 0) :
    ¬ P.synced fs (toggleAt i σ) i ∧ ¬ P.opposed fs (toggleAt i σ) i := by
  obtain ⟨b,d,z,w,y,u,h⟩ := P.oct_pinch hs ht surface links op nz small
  have on' := (P.pinch_time hs ht surface links op nz small h).2.2 (fun k => other (P.net_zero fs k))
  obtain ⟨a,g⟩ := h.other
  exact ⟨fun same => other (P.synced_zero ht surface same),
    fun off => (P.opposed_gate ht surface off g).2 on'⟩

theorem Setup.joined_oct_product (P : Setup G v x l f c) (hs : P.live σ)
    (ht : P.live (toggleAt i σ)) (surface : Surface (cut G v).edge x fs)
    (links : ConnectedLinks (cut G v).edge fs) (one : P.joined fs i)
    (small : (fs.flatMap (P.collarAt i)).length ≤ 8) :
    P.net fs σ i * P.net fs (toggleAt i σ) i = 0 := by
  by_cases nz : P.net fs σ i = 0
  · simp [nz]
  have op := (P.joined_cases hs surface one).resolve_left (fun h => nz (P.synced_zero hs surface h))
  have other : P.net fs (toggleAt i σ) i = 0 := by
    apply byContradiction
    intro k
    have m := P.oct_mixed_next hs ht surface links op nz small k
    exact (P.joined_cases ht surface one).elim m.1 m.2
  simp [other]

end Xinghan.Joint
