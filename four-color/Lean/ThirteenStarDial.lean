import ThirteenStarAlign

/-! 一条边的另一端是内点时，C 端的起伏在模六下与外点无关。
唯一的例外是在中间块仍自由、且可通至根一侧的 BC 点。 -/

namespace Xinghan.Joint

open Classical

variable {x y z : ViewPair} {u v w : Frame}

variable {a b c : ViewPair}

noncomputable def Frame.residue (u : Frame) : Int :=
  if u.lb then 2 else if u.lc then -2 else if u.la then 1 else if u.ld then -1 else 0

theorem ViewPair.rise_mod (p : x.now.fixedAD) (q : y.now.lc)
    (off : ¬y.mid.insideBC) : (x.rise y - y.mid.residue) % 6 = 0 := by
  simp only [rise,p,q.1,q.2,ite_false,ite_true,riseC,off,Frame.residue]
  split <;> split <;> simp <;> split <;> decide

noncomputable def ViewPair.height (x y : ViewPair) : Int :=
  if y.now.ad then y.rise x else y.mid.residue

noncomputable def ViewPair.dial (x a y b : ViewPair) : Int :=
  4 * x.height y + 6 * unitOf (a.phase b)

theorem ViewPair.lift_change (m : (x.height z - x.height y - 2) % 6 = 0)
    (e : a.phase b ↔ ¬ a.phase c) :
    (x.dial a z c - x.dial a y b - 2) % 12 = 0 := by
  unfold dial unitOf
  by_cases i : a.phase b
  · simp only [i,e.mp i,ite_true,ite_false]
    omega
  have k : a.phase c := not_not.mp (mt e.mpr i)
  simp only [i,k,ite_true,ite_false]
  omega

theorem ViewPair.lift_stay (m : (x.height z - x.height y) % 6 = 0)
    (e : a.phase b ↔ a.phase c) :
    (x.dial a z c - x.dial a y b) % 12 = 0 := by
  simp only [dial,e]
  omega

theorem ViewPair.dial_two (s : x.aligned y z a b c) (p : x.now.lb)
    (m : y.now.ad) (n : z.now.ad) :
    (x.dial a z c - x.dial a y b - 2) % 12 = 0 := by
  have t := aligned_rot s
  have r := aligned_flip t
  have j := (Frame.ex_ad s.1.2.1).mp m
  have k := (Frame.ex_ad s.1.2.2).mp n
  apply lift_change _ (outer_phase r.2.1 (aligned_outer r j) k (Frame.ex_blue s.1.1 p))
  have e := (aligned_full s p n).1
  rw [six_rotate,six_outer t.2.1 m n (.inl p.1)] at e
  simp only [height,n,m,ite_true]
  omega

theorem ViewPair.dial_in (s : x.aligned y z a b c) (p : x.now.lb)
    (m : y.now.bc) (n : z.now.ad) (r : b.mid.rootD)
    (clear : ¬y.mid.insideBC ∨ a.mid.insideBC) :
    (x.dial a z c - x.dial a y b - 2) % 12 = 0 := by
  have q := other_cyan s.2.1 p m
  obtain ⟨flip,off⟩ := aligned_inner s p q n r
  apply lift_change _ flip
  have t := aligned_rot (aligned_rot s)
  have k := rise_mod (aligned_outer t n) q (clear.elim id off)
  have h := (aligned_full s p n).1
  rw [← six_rotate z, six_inner t.2.1 n (.inl p.1) m] at h
  have l := mt s.2.1.2.1.1.mp (not_not.mpr m)
  simp only [height,l,n,ite_true,ite_false]
  omega

theorem ViewPair.dial_out (s : x.aligned y z a b c) (p : x.now.lb)
    (m : y.now.ad) (n : z.now.bc) (r : x.mid.rootD)
    (clear : ¬z.mid.insideBC ∨ a.mid.insideBC) :
    (x.dial a z c - x.dial a y b) % 12 = 0 := by
  have t := aligned_rot s
  have w := aligned_flip t
  have l := (Frame.ex_ad s.1.2.1).mp m
  have q := other_cyan (patch_rotate (patch_turn s.2.1)) p n
  have q' := Frame.ex_cyan s.1.2.2 q
  have p' := Frame.ex_blue s.1.1 p
  have rev := aligned_rot w
  obtain ⟨e,h,d⟩ := aligned_full rev q' l
  have phase' := (phase_bc w.2.1 (aligned_outer w l) q' p' d).1
    ((six_rotate b c a).trans e)
  apply lift_stay _ phase'
  have off := (aligned_inner rev q' p' l r).2
  have f := rise_mod (aligned_outer t m) q
    (clear.elim id (fun ha hz => off hz ha))
  rw [← six_rotate y, six_inner t.2.1 m n (.inl p.1)] at h
  have miss := mt s.2.1.2.2.1.1.mp (not_not.mpr n)
  simp only [height,miss,m,ite_true,ite_false]
  omega

end Xinghan.Joint
