import ThirteenStarRelay

/-! 把相对的边值直接作为例外点的高度，重新得到模十二。 -/

namespace Xinghan.Joint

open Classical

variable {x y z : ViewPair} {u v w : Frame}


variable {a b c : ViewPair}

noncomputable def ViewPair.calibrated (a b : ViewPair) (n : Int) :=
  4*n + 6 * unitOf (a.phase b)

theorem ViewPair.enter_fixed (s : x.aligned y z a b c)
    (p : x.now.lb) (m : y.now.bc) (n : z.now.ad) (r : b.mid.rootD) :
    (x.dial a z c - a.calibrated b (z.rise y) - 2) % 12 = 0 := by
  have y' := other_cyan s.2.1 p m
  have f := (aligned_inner s p y' n r).1
  have h := (aligned_full s p n).1
  rw [← six_rotate z, six_inner (aligned_rot (aligned_rot s)).2.1 n (.inl p.1) m] at h
  simp only [dial,height,n,ite_true,calibrated,unitOf]
  split <;> split <;> first | omega | grind only

theorem ViewPair.leave_fixed (s : x.aligned y z a b c)
    (p : x.now.lb) (m : y.now.ad) (n : z.now.bc) :
    (a.calibrated c (y.rise z) - x.dial a y b) % 12 = 0 := by
  have t := aligned_rot s
  have w := aligned_flip t
  have l := (Frame.ex_ad s.1.2.1).mp m
  have q := other_cyan (patch_rotate (patch_turn s.2.1)) p n
  have q' := Frame.ex_cyan s.1.2.2 q
  have p' := Frame.ex_blue s.1.1 p
  obtain ⟨e,h,d⟩ := aligned_full (aligned_rot w) q' l
  have phase' := (phase_bc w.2.1 (aligned_outer w l) q' p' d).1
    ((six_rotate b c a).trans e)
  rw [← six_rotate y,six_inner t.2.1 m n (.inl p.1)] at h
  simp only [dial,height,m,ite_true,calibrated,phase']
  omega

end Xinghan.Joint
