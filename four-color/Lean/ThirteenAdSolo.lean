import ThirteenAdArc

/-! 单行读数。未处在固定的 r 根区时，末帧的 C 等价于下一段首帧的 A。 -/

namespace Xinghan.Joint

def Frame.solo (u : Frame) : Prop :=
  u.good ∧ ¬(u.a ∧ u.d) ∧ ¬(u.b ∧ u.c) ∧ ¬u.root

def Frame.across (u v : Frame) : Prop :=
  (u.ad → v.ad → (u.a ↔ v.d) ∧ (u.d ↔ v.a)) ∧
  (u.bc → v.bc → (u.b ↔ v.c) ∧ (u.c ↔ v.b))

structure Frame.Trip (u v w : Frame) : Prop where
  first : u.solo
  second : v.solo
  third : w.solo
  left : u.across v
  top : v.across w
  right : w.across u

variable {u v w a b d i k : Frame}

/-- 两段各有自己的 P 端读数。只要求第三点 d 的 P 色前后相同。 -/
structure Frame.Turn (u v w a b d i k : Frame) : Prop where
  start : Trip u v w
  middle : Trip a b d
  back : Trip i k w
  first : ViewPair.traverse ⟨u,a⟩ ⟨v,b⟩ ⟨w,d⟩
  last : ViewPair.traverse ⟨a,i⟩ ⟨b,k⟩ ⟨d,w⟩
  bc : u.bc
  bc' : v.bc
  bc'' : i.bc
  bc''' : k.bc
  ad : w.ad

theorem Frame.Turn.oppose (t : Turn u v w a b d i k) :
    (a.c → b.bd → u.b ∧ i.b) ∧ (a.b → b.ac → u.c ∧ i.c) := by
  obtain ⟨⟨h₁,h₂,h₃,x₁,x₂,x₃⟩,⟨h₄,h₅,h₆,x₄,x₅,x₆⟩,⟨h₇,h₈,_,x₇,x₈,x₉⟩,
    first,last,a₁,a₂,a₃,a₄,a₅⟩ := t
  simp only [ViewPair.traverse,ViewPair.leg,ViewPair.witness,disjoint,exclude,solo,across,
    prevNonC,prevAD,prevBC,prevA,prevC,good,nonD,Frame.ad,Frame.bc,ac,bd] at *
  grind only

end Xinghan.Joint
