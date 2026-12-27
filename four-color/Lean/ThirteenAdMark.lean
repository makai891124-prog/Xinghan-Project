import ThirteenAdJump

/-! 中间块中只有两类边可能承担差额。 -/

namespace Xinghan.Joint

open Classical

variable {i k m : ViewPair} {x y : Frame}

theorem ViewPair.no_CD (t : i.triangle k m)
    (a : i.now.mobileBC) (b : k.now.mobileBC)
    (c : i.mid.lc) (d : k.mid.ld) : False := by
  have gi := t.1.1
  have gk := t.2.1.1
  have gm := t.2.2.1.1
  have ij := t.1.2.1
  have jk := t.2.1.2.1
  have ki := t.2.2.1.2.1
  have ik := t.2.2.1.2.2.1
  have kj := t.2.1.2.2.1
  have w := t.1.2.2.2.1
  have u := t.2.2.2
  clear t
  simp only [valid,next,witness,Frame.mobileBC,Frame.lc,Frame.ld,Frame.disjoint,
    Frame.mixed,Frame.link,Frame.good,Frame.exclude,Frame.prevNonC,Frame.prevBC,Frame.prevAD,
    Frame.prevA,Frame.prevC,Frame.root,Frame.nonD,Frame.roam,Frame.ac,Frame.bd,Frame.ad,
    Frame.bc] at *
  grind only

def Frame.cutAC (x y : Frame) := x.lc ∧ y.la
def Frame.cutD (x y : Frame) := x.mobileBC ∧ ¬x.side ∧ y.ld

noncomputable def Frame.gradient (x y : Frame) : Int :=
  unitOf (x.switchAC y) - unitOf (y.switchAC x)
    - (unitOf (x.switchD y) - unitOf (y.switchD x))

theorem Frame.gradient_bound (a : x.good) (b : y.good) :
    -1 ≤ x.gradient y ∧ x.gradient y ≤ 1 := by
  simp only [gradient,unitOf,switchAC,switchD,mobileBC,lc,la,ld]
  simp only [good,bc,ad] at a b
  grind only

theorem Frame.cutD_iff (a : x.good) : x.switchD y ↔ x.cutD y := by
  simp only [switchD,cutD,rd,good,mobileBC,bc,ad] at *
  grind only

theorem ViewPair.gradient_cut (t : i.triangle k m) (a : i.now.mobileBC) (b : k.now.mobileBC) :
    i.mid.gradient k.mid =
      unitOf (i.mid.cutAC k.mid) - unitOf (k.mid.cutAC i.mid)
      - (unitOf (i.mid.cutD k.mid) - unitOf (k.mid.cutD i.mid)) := by
  have left : i.mid.switchAC k.mid ↔ i.mid.cutAC k.mid := by
    unfold Frame.switchAC Frame.cutAC
    exact ⟨fun ⟨c,d⟩ => ⟨c,d.resolve_right (no_CD t a b c)⟩, fun h => ⟨h.1,.inl h.2⟩⟩
  have right : k.mid.switchAC i.mid ↔ k.mid.cutAC i.mid := by
    unfold Frame.switchAC Frame.cutAC
    exact ⟨fun ⟨c,d⟩ => ⟨c,d.resolve_right (no_CD (symm t) b a c)⟩, fun h => ⟨h.1,.inl h.2⟩⟩
  simp only [Frame.gradient,left,right,Frame.cutD_iff t.1.1.2.1,
    Frame.cutD_iff t.2.1.1.2.1]

theorem Frame.cut_nonzero (a : x.good) (b : y.good) :
    (unitOf (x.cutAC y) - unitOf (y.cutAC x)
       - (unitOf (x.cutD y) - unitOf (y.cutD x)) = 1) ↔
    x.cutAC y ∨ y.cutD x := by
  simp only [unitOf,cutAC,cutD,good,mobileBC,lc,la,ld,bc,ad] at *
  grind only

end Xinghan.Joint
