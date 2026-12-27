import ThirteenAdFace

/-! 同一条自由 BC 边改读侧别时，原有整数边权能改变多少。 -/

namespace Xinghan.Joint

open Classical

def Frame.mobileBC (s : Frame) := s.b ∧ s.c
def Frame.anchoredAD (s : Frame) := s.ad ∧ ¬(s.a ∧ s.d)
def Frame.switchAC (x y : Frame) := x.lc ∧ (y.la ∨ y.ld)
def Frame.switchD (x y : Frame) := x.mobileBC ∧ x.rd ∧ y.ld

def ViewPair.relabel (u : ViewPair) (θ : Bool) : ViewPair :=
  ⟨u.now.relabel θ,u.mid⟩

variable {x y : ViewPair}

theorem ViewPair.switch_cross
    (m : x.now.mobileBC) (n : y.now.mobileBC) (p : x.now.good) (q : y.now.good)
    (a : x.mid.good) (b : y.mid.good) (l : x.mid.link y.mid)
    (same : x.now.side ↔ y.now.side) (θ : Bool) :
    (x.relabel θ).cross (y.relabel θ) ↔
    if (x.now.relabel θ).side then x.mid.switchAC y.mid else x.mid.switchD y.mid := by
  cases θ <;>
    simp only [relabel,Frame.relabel,cross,leftBank,rightBank,east,west,north,south,swap,
      Frame.switchAC,Frame.switchD,Frame.mobileBC,Frame.link,Frame.roam,Frame.good,
      Frame.la,Frame.lb,Frame.lc,Frame.ld,Frame.ra,Frame.rd,Frame.ad,Frame.bc,
      Bool.false_eq_true,ite_false,ite_true] at * <;>
    grind only

theorem Frame.still {u : Frame} (p : u.good) (a : u.bc) (fix : ¬u.mobileBC) :
    ((u.relabel true).ra ↔ u.ra) ∧ ((u.relabel true).rd ↔ u.rd) ∧
    ((u.relabel true).la ↔ u.la) ∧ ((u.relabel true).ld ↔ u.ld) := by
  simp only [relabel,ra,rd,la,ld,good,bc,ad,mobileBC,ite_true] at *
  grind only

theorem ViewPair.still_cross
    (p : x.now.good) (q : y.now.good) (a : x.now.bc) (b : y.now.bc)
    (fix : ¬x.now.mobileBC) (l : x.now.link y.now) :
    (x.relabel true).cross (y.relabel true) ↔ x.cross y := by
  have no : ¬ y.now.mobileBC := fun m => fix ⟨(l.2.1 a b).1.mpr m.2,(l.2.1 a b).2.mpr m.1⟩
  obtain ⟨t,u,v,w⟩ := Frame.still p a fix
  obtain ⟨r,s,i,j⟩ := Frame.still q b no
  simp only [relabel,cross,leftBank,rightBank,east,west,north,south,swap,t,u,v,w,r,s,i,j]
  rfl

theorem Frame.mobile_not_ad {x : Frame} (m : x.mobileBC) (p : x.good) : ¬x.ad := by
  exact fun k => p.mp k (.inl m.1)

end Xinghan.Joint
