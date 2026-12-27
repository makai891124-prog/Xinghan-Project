import ThirteenInnerResult

/-! 小块同一条自由 BC 边。两段各取真实的一行，第三点的前驱也用自己的实际标记。 -/

namespace Xinghan.Joint

def Frame.single (u : Frame) : Prop :=
  u.good ∧ ¬(u.a ∧ u.d) ∧ ¬(u.b ∧ u.c)

variable {u v w a b d i k z : Frame}

structure Frame.Crossing (u v w a b d i k z : Frame) : Prop where
  x : u.single
  y : v.single
  t : w.single
  xy : u.across v
  yt : v.across w
  tx : w.across u
  r : i.single
  s : k.single
  f : z.single
  rs : i.across k
  sf : k.across z
  fr : z.across i
  same : v.ad ↔ k.ad
  also : w.ad ↔ z.ad
  left : u.bc
  right : i.bc
  first : a.bc
  other : b.bc
  top : d.ad
  middle : Trip a b d
  fw : ViewPair.traverse ⟨u,a⟩ ⟨v,b⟩ ⟨w,d⟩
  bw : ViewPair.traverse ⟨a,i⟩ ⟨b,k⟩ ⟨d,z⟩

theorem Frame.Crossing.from_B (t : Crossing u v w a b d i k z) (h : a.b)
    (p : v.a ∨ v.bc) : u.c ∧ i.c := by
  obtain ⟨g,j,l,m,n,o,r,s,f,rs,sf,fr,same,also,left,right,first,other,top,⟨ha,hb,hd,ab,bd₀,da⟩,fw,bw⟩ := t
  simp only [ViewPair.traverse,ViewPair.leg,ViewPair.witness,disjoint,exclude,single,solo,
    across,prevNonC,prevAD,prevBC,prevA,prevC,good,nonD,Frame.ad,Frame.bc,ac,bd] at *
  grind only

theorem Frame.Crossing.from_C (t : Crossing u v w a b d i k z) (h : a.c)
    (p : k.prevA ∨ k.bc) : u.b ∧ i.b := by
  obtain ⟨g,j,l,m,n,o,r,s,f,rs,sf,fr,same,also,left,right,first,other,top,⟨ha,hb,hd,ab,bd₀,da⟩,fw,bw⟩ := t
  simp only [ViewPair.traverse,ViewPair.leg,ViewPair.witness,disjoint,exclude,single,solo,
    across,prevNonC,prevAD,prevBC,prevA,prevC,good,nonD,Frame.ad,Frame.bc,ac,bd] at *
  grind only
end Xinghan.Joint
