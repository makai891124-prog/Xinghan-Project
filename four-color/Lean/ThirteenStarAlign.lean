import ThirteenStarPhase

/-! 一个面在两个方向上的交点标记。两边同取自由 BC 且能通至根一侧会冲突。 -/

namespace Xinghan.Joint

open Classical

variable {x y z : ViewPair} {u v w : Frame}


variable {a b c : ViewPair}

theorem Frame.ex_ad (e : u.exchanged v) : u.ad ↔ v.ad :=
  or_congr e.2.2.1 e.2.2.2.2.2

theorem Frame.ex_blue (e : u.exchanged v) (p : u.lb) : v.lc :=
  ⟨e.2.2.2.1.mp p.1,mt e.2.2.2.2.1.mpr p.2⟩

theorem Frame.ex_cyan (e : u.exchanged v) (p : u.lc) : v.lb :=
  ⟨e.2.2.2.2.1.mp p.1,mt e.2.2.2.1.mpr p.2⟩

theorem ViewPair.outer_phase (s : x.patch y z) (l : x.now.fixedAD)
    (d : y.now.ad) (q : z.now.lc) : z.phase x ↔ ¬ z.phase y := by
  have m : x.now.ad := l.elim (fun k => .inl k.1) (fun k => .inr k.1)
  have e := s.2.2.2.1.1.1 m d
  have n := s.2.1.2.2.1
  rcases l with a|b
  · exact phase_ad s a ⟨e.1.mp a.1,mt e.2.mpr a.2.1,n⟩ q
  have k := phase_ad (patch_turn s) ⟨e.2.mp b.1,mt e.1.mpr b.2.1,n⟩ b q
  grind only

def ViewPair.aligned (x y z a b c : ViewPair) :=
  x.paired y z a b c ∧ x.patch y z ∧ a.patch b c ∧ x.six y z + a.six b c = 2

theorem ViewPair.aligned_rot (s : x.aligned y z a b c) : y.aligned z x b c a := by
  refine ⟨⟨s.1.2.1,s.1.2.2,s.1.1⟩,patch_rotate s.2.1,patch_rotate s.2.2.1,?_⟩
  rw [← six_rotate,← six_rotate a]
  exact s.2.2.2

theorem ViewPair.aligned_flip (s : x.aligned y z a b c) : a.aligned b c x y z :=
  ⟨paired_flip s.1,s.2.2.1,s.2.1,(Int.add_comm _ _).trans s.2.2.2⟩

theorem ViewPair.aligned_outer (s : x.aligned y z a b c)
    (m : x.now.ad) : x.now.fixedAD :=
  fixed_outer s.1 (six_law s.2.1) (six_law s.2.2.1) m s.2.1.1.2.2.1
    (by have := s.2.2.2; omega)

theorem ViewPair.aligned_full (s : x.aligned y z a b c)
    (p : x.now.lb) (m : z.now.ad) :
    x.six y z = 2 ∧ a.six b c = 0 ∧ x.mid.rootD :=
  have res := first_full s.1 (six_law s.2.1) (six_law s.2.2.1) p m s.2.2.2
  ⟨res.1,res.2.1,res.2.2.2⟩

theorem ViewPair.other_cyan (s : x.patch y z)
    (p : x.now.lb) (m : y.now.bc) : y.now.lc := by
  have e := s.2.2.2.1.1.2.1 (.inl p.1) m
  exact ⟨e.1.mp p.1,mt e.2.mpr p.2⟩

theorem ViewPair.aligned_inner (s : x.aligned y z a b c)
    (p : x.now.lb) (q : y.now.lc) (m : z.now.ad) (r : b.mid.rootD) :
    (a.phase b ↔ ¬ a.phase c) ∧ (a.mid.insideBC → ¬ y.mid.insideBC) := by
  obtain ⟨h,k,l⟩ := aligned_full s p m
  have left := aligned_rot (aligned_rot s)
  have right := aligned_flip left
  have fv := aligned_outer left m
  have fw := aligned_outer right ((Frame.ex_ad s.1.2.2).mp m)
  have xbc := phase_bc left.2.1 fv p q l
  have reversed := patch_rotate (patch_rotate (patch_turn s.2.2.1))
  have zbc := phase_bc reversed fw (Frame.ex_cyan s.1.2.1 q) (Frame.ex_blue s.1.1 p) r
  have eq : c.six b a = 0 := by
    rw [six_rotate c,six_turn,k,Int.neg_zero]
  have u := zbc.2.1 eq
  refine ⟨by grind only,?_⟩
  intro i j
  have ad := (xbc.2.2 j).1 ((six_rotate _ _ _).trans h)
  have da := (zbc.2.2 i).2 eq
  have tt := s.1.2.2.2.2.2.2.2
  rcases fv with b|b
  · exact b.2.1 (tt.mpr da)
  exact b.2.1 ad

end Xinghan.Joint
