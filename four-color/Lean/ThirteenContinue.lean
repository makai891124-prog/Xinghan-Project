import ThirteenContact

/-! 只代入有向计数两端，第三点与两侧路径始终是变量。 -/

namespace Xinghan.Joint

open Classical

variable {x y z : ViewPair}

/-- 中间块的 r 侧固定 A。 -/
def Frame.rootA (k : Frame) := k.a ∧ k.root

/-- 正向计数停止延续时，对面两端的必要取色关系。 -/
def ViewPair.endsAt (x y z : ViewPair) :=
  z.contact ∧
  (((x.now.la ∧ x.mid.lc) ∧ ((y.now.ld ∧ y.mid.rootA) ∨ (y.now.lc ∧ y.mid.lb))) ∨
    (((x.now.la ∧ x.mid.rootA) ∨ (x.now.lc ∧ x.mid.lc)) ∧ (y.now.ld ∧ y.mid.lb))) ∧
  ¬ y.localMark x ∧ ¬ x.localMark z ∧ ¬ z.localMark x ∧
    ¬ y.localMark z ∧ ¬ z.localMark y

theorem ViewPair.replace_contact {a b c d : Frame} (h : x.patch y z)
    (a₁ : x.now = a) (a₂ : x.mid = b) (b₁ : y.now = c) (b₂ : y.mid = d)
    (k : ViewPair.patch ⟨a,b⟩ ⟨c,d⟩ z →
      ViewPair.continues ⟨a,b⟩ ⟨c,d⟩ z ∨
      ViewPair.endsAt ⟨a,b⟩ ⟨c,d⟩ z) :
    x.continues y z ∨ x.endsAt y z := by
  subst a b c d
  exact k h

local macro "read_outer " v:ident " at " g:term:max : tactic =>
  `(tactic| first
    | exact Frame.la_at $v ($g).1 | exact Frame.ld_at $v ($g).1
    | exact Frame.lc_at $v ($g).1
    | exact Frame.bc_out $v ($g).1 ($g).2.2.1 ($g).2.2.2)

local macro "read_inner " v:ident " at " g:term:max : tactic =>
  `(tactic| first
    | exact Frame.la_at $v ($g).2.1 | exact Frame.lb_at $v ($g).2.1
    | exact Frame.lc_at $v ($g).2.1 | exact Frame.ld_at $v ($g).2.1
    | exact Frame.ra_at $v ($g).2.1 | exact Frame.rd_at $v ($g).2.1)

set_option maxHeartbeats 4000000 in
theorem ViewPair.continue_or_contact (h : x.patch y z) (m : x.localMark y) :
    x.continues y z ∨ x.endsAt y z := by
  have t := ViewPair.mark_out h.1 h.2.1 m
  clear m
  rcases t with ⟨⟨a,b⟩,⟨c,d|d⟩|⟨c,d|d⟩|⟨c,d⟩⟩ | ⟨⟨a,b⟩,c,d⟩ |
    ⟨⟨a,b⟩,⟨c,d⟩|⟨c,d⟩|⟨c,d⟩⟩ |
    ⟨⟨a,b⟩,⟨c,d⟩|⟨c,d⟩|⟨c,d⟩⟩ | ⟨⟨a,b|b⟩,c,d⟩
  all_goals
    apply ViewPair.replace_contact h
      (by read_outer a at h.1) (by read_inner b at h.1)
      (by read_outer c at h.2.1) (by read_inner d at h.2.1)
    clear h a b c d
    simp [patch,outside,route,traverse,leg,continues,endsAt,contact,Frame.rootA,localMark,correction,reverseBC,
      restore,cross,leftBank,rightBank,east,west,north,south,swap,witness,
      Frame.link,Frame.mixed,Frame.good,Frame.disjoint,Frame.exclude,
      Frame.la,Frame.lb,Frame.lc,Frame.ld,Frame.ra,Frame.rd,Frame.prevNonC,Frame.prevBC,
      Frame.prevAD,Frame.nonD,Frame.prevA,Frame.prevC,Frame.root,Frame.roam,Frame.bd,Frame.ac,
      Frame.ad,Frame.bc,Classical.em]
    all_goals grind (branches := 1500) only

end Xinghan.Joint
