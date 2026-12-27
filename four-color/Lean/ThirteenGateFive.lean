import ThirteenPinnedGate

/-! 相邻 AD 分量单翻后只用前五步，提前离开时不补其余记录。 -/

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

open Xinghan.Fixed (Stuck5 runRole run5 paletteAt)

theorem Setup.five_other (P : Setup G v x l f c) (hs : Fixed.Stuck5 G v x f (P.start σ)) :
    Fixed.Good G v (P.half σ) ∧ Same (lanePin x l) c (P.half σ) ∧
      mask (P.half σ) ≠ mask c := by
  have s := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart s.2.1
  obtain ⟨hd,sd⟩ := Fixed.back5_valid P.wheel P.finite s.1 ch hs
  obtain ⟨i,_,ne⟩ := (Twin.endpoint_loss P.wheel P.finite s.1 ch P.pair hs).1
  exact ⟨hd,fun j h => (sd j h).trans (s.2.1 j h),
    fun eq => ne (congrFun (eq.trans s.2.2.symm) i)⟩

theorem Setup.same_after_five (P : Setup G v x l f c) (hs : Fixed.Stuck5 G v x f (P.start σ))
    (ht : Fixed.Stuck5 G v x f (P.start τ)) :
    mask (P.half σ) = mask (P.half τ) := by
  obtain ⟨m,n,two⟩ := P.masks
  obtain ⟨ps,ss,ns⟩ := P.five_other hs
  obtain ⟨pt,st,nt⟩ := P.five_other ht
  rcases two c P.proper (fun _ _ => rfl) with e|e
  · exact ((two _ ps ss).resolve_left (fun a => ns (a.trans e.symm))).trans
      ((two _ pt st).resolve_left (fun a => nt (a.trans e.symm))).symm
  · exact ((two _ ps ss).resolve_right (fun a => ns (a.trans e.symm))).trans
      ((two _ pt st).resolve_right (fun a => nt (a.trans e.symm))).symm

/-- 第五时刻在 BC 组时，第二时刻不可能为 D。 -/
theorem no_second_D {a b d e : Ink}
    (s : Ten.Follows a b) (t : Ten.Follows b d) (u : Ten.Follows d e)
    (bc : e = B ∨ e = C) : a ≠ D := by
  intro ad
  have bb := s.1.mpr ad
  have dc := t.2.mpr bb
  rcases bc with h|h
  · exact nomatch dc.symm.trans (u.1.mp h)
  exact nomatch dc.symm.trans (u.2.mp h)

theorem Setup.five_clash (P : Setup G v x l f c) (hs : Stuck5 G v x f (P.start σ))
    (uz : (cut G v).edge u z)
    (au : P.start σ u = f A) (bz : P.start σ z = f B)
    (path : Link (cut G v).edge (P.start σ) (f A) (f C) (x p) u)
    (hu : mask (P.half σ) u = (f B).1) (hz : mask (P.half σ) z = (f B).1) :
    False := by
  let R := runRole G v x f (P.start σ)
  have ok := valid (pin := lanePin x l) P.proper σ
  have ch := Twin.chart_of_same P.chart ok.2.1
  have step := Fixed.role5_step P.wheel ok.1 ch hs
  have val := Fixed.role5_spec P.wheel ok.1 ch hs
  have start (a) : f (R 0 a) = P.start σ a := val 0 (by decide) a
  have clean {a} (m : a ∈ l) (bc : mask (P.half σ) a = (f B).1) : R 2 a ≠ D := by
    rw [mask,Setup.half,Fixed.back5,ite_eq_left m] at bc
    have two := Fixed.two_in_one_bit (f B) (f C) (f (R 5 a)) (fun h => nomatch P.chart.separate h)
      P.pair bc
    exact no_second_D (Ten.links (step a 2 (by decide))) (Ten.links (step a 3 (by decide)))
      (Ten.links (step a 4 (by decide))) (two.imp (fun e => P.chart.separate e)
        (fun e => P.chart.separate e))
  have next (a) (h : R 1 a = A ∨ R 1 a = C) (n : R 2 a ≠ D) : R 2 a = A := by
    have v : Ten.Follows (R 1 a) (R 2 a) := Ten.links (step a 1 (by decide))
    cases e : R 2 a <;> unfold Ten.Follows at v <;> grind only
  have a0 := P.chart.separate ((start u).trans au)
  have b0 := P.chart.separate ((start z).trans bz)
  have a1 : R 1 u = A := by
    rcases Roles.touched (step u 0 (by decide)) path with h|h
    · exact h.2
    exact nomatch a0.symm.trans h.1
  have z1 : R 1 z = C := (Ten.links (step z 0 (by decide))).2.mpr b0
  obtain ⟨mu,mz⟩ := P.finite.2 _ _ uz
  have same := (next u (.inl a1) (clean mu hu)).trans (next z (.inr z1) (clean mz hz)).symm
  exact Fixed.run5_good ok.1 x f 2 u z uz ((val 2 (by decide) u).symm.trans
    ((congrArg (paletteAt f 2) same).trans (val 2 (by decide) z)))

theorem Setup.free_contact (P : Setup G v x l f c)
    (hs : P.live σ) (ht : Stuck5 G v x f (P.start (toggleAt j σ)))
    (surface : Surface (cut G v).edge x fs)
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
  have d := (P.ad_two ad σ).resolve_left (fun old =>
    P.cross_mask_clash hs uz ad old bz (path.step (.inr uy) (.inl old)) hu hz)
  apply byContradiction
  intro no
  have keep := P.protect_ac surface links ad tu grad d uy my path (by
    intro a b gate ta way
    have aa : mask c a ≠ (f B).1 := fun k => ad ((P.tag_mask tu ta).trans k)
    have anti : ¬ P.alignedAt σ a := fun k => off (P.ad_sync hs aa k (P.tag_walk ta tu))
    exact no ⟨a,b,gate,P.a_port hs aa anti way⟩)
  have au := (P.ad_two ad (toggleAt j σ)).resolve_right
    (fun h => (P.flip_at_tag σ j u).mpr tu (d.trans h.symm))
  have eq : P.start σ z = P.start (toggleAt j σ) z :=
    byContradiction fun k => ad ((P.tag_mask tu ((P.flip_at_tag σ j z).mp k)).trans (P.owner_tag mz).1)
  obtain ⟨mu,mz'⟩ := P.finite.2 _ _ uz
  apply P.five_clash ht uz au (eq.symm.trans bz) (keep.step (.inr uy) (.inl au))
  · rw [← P.same_after_five hs.1 ht]
    exact (P.fifth_bc hs mu).mpr hu
  · rw [← P.same_after_five hs.1 ht]
    exact (P.fifth_bc hs mz').mpr hz

end Xinghan.Joint
