import ThirteenTogether

/-!
# 控制 BC 分量上的新边权

一张面所含的本位顶点称为内点。用整块边权的六倍作外边的值。
外点和内点之间只读出发列与中间块。内点相连时边权为零。
-/

namespace Xinghan.Joint

open Classical

variable {x y z : ViewPair} {u v w : Frame}

def Frame.fixedAD (u : Frame) := u.la ∨ u.ld

def Frame.rootD (u : Frame) := u.d ∧ u.root

def Frame.insideBC (u : Frame) := u.b ∧ u.c ∧ u.side

noncomputable def ViewPair.riseB (x y : ViewPair) : Int :=
  if y.mid.rootD then
    if x.mid.rootA then (if x.now.a then 4 else -2)
    else 2 * unitOf (x.mid.lc ∨ (x.now.d ∧ x.mid.insideBC))
  else if y.mid.ld then (if x.mid.lb then 1 else 2 * unitOf (x.mid.la ∨ x.mid.lc))
  else if y.mid.la then -unitOf (x.mid.lb ∨ x.mid.ld)
  else if y.mid.lc then unitOf (x.mid.lb ∨ x.mid.ld)
  else 0

noncomputable def ViewPair.riseC (x y : ViewPair) : Int :=
  if y.mid.lb then (if x.now.d ∧ x.mid.rootA then -4 else 2)
  else if y.mid.lc then (if x.now.a ∧ x.mid.rootA then 4 else -2)
  else if y.mid.insideBC then (if x.now.a ↔ x.mid.rootA then 2 else -2)
  else if y.mid.la then 1 else if y.mid.ld then -1 else 0

noncomputable def ViewPair.rise (x y : ViewPair) : Int :=
  if x.now.fixedAD then
    if y.now.b then x.riseB y else if y.now.c then x.riseC y else 0
  else 0

noncomputable def ViewPair.edgeSix (x y : ViewPair) : Int :=
  if x.now.ad ∧ y.now.ad then 6 * x.delta y
  else x.rise y - y.rise x

noncomputable def ViewPair.six (x y z : ViewPair) : Int :=
  x.edgeSix y + y.edgeSix z + z.edgeSix x

theorem ViewPair.edgeSix_reverse (x y : ViewPair) : x.edgeSix y = - y.edgeSix x := by
  have := x.delta_reverse y
  unfold edgeSix
  split <;> split <;> first | omega | grind only

theorem ViewPair.six_rotate (x y z : ViewPair) : x.six y z = y.six z x := by
  unfold six
  omega

theorem ViewPair.six_turn (x y z : ViewPair) : x.six y z = -y.six x z := by
  have := x.edgeSix_reverse y
  have := y.edgeSix_reverse z
  have := z.edgeSix_reverse x
  unfold six
  omega

theorem ViewPair.no_rise (x y : ViewPair) (h : x.outside) (k : x.now.bc) : x.rise y = 0 := by
  have no : ¬ x.now.fixedAD := fun m => h.1.mp (m.elim (fun a => .inl a.1)
    (fun d => .inr d.1)) k
  simp [rise,no]

theorem ViewPair.six_outer (h : x.patch y z)
    (a : x.now.ad) (b : y.now.ad) (c : z.now.bc) :
    x.six y z = 6 * (unitOf (x.localMark y) - unitOf (y.localMark x)) +
      y.rise z - x.rise z := by
  have g := h.2.2.1
  have n := mt g.1.mp (not_not.mpr c)
  simp only [six,edgeSix,a,b,n,and_self,ite_true,false_and,and_false,ite_false,
    x.delta_mark y h.1 h.2.1, z.no_rise x g c,z.no_rise y g c]
  omega

theorem ViewPair.six_inner (h : x.patch y z)
    (_a : x.now.ad) (b : y.now.bc) (c : z.now.bc) :
    x.six y z = x.rise y - x.rise z := by
  have g := h.2.2.1
  have n := mt g.1.mp (not_not.mpr c)
  have t := mt h.2.1.1.mp (not_not.mpr b)
  simp only [six,edgeSix,n,t,false_and,and_false,ite_false,
    y.no_rise x h.2.1 b,y.no_rise z h.2.1 b,z.no_rise x g c,z.no_rise y g c]
  omega

end Xinghan.Joint
