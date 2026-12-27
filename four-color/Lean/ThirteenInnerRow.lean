import ThirteenInnerGate

/-! 在内侧 A、D 边的一次来回中，中间 B 和中间 C 分别限制两端。
第三点只用前后侧向校正，不要求把出发者当作返回者。 -/

namespace Xinghan.Joint

variable {u v w a b d i k z : Frame}

theorem Frame.inner_row
    (s : u.solo) (t : v.solo) (r : i.solo) (q : k.solo)
    (h : u.across v) (g : i.across k)
    (a₀ : u.bc) (b₀ : v.bc) (a₁ : i.bc) (b₁ : k.bc)
    (mid : a.solo) (last : b.solo) (third : d.solo)
    (ha : a.a) (hb : b.d)
    (fw : ViewPair.traverse ⟨u,a⟩ ⟨v,b⟩ ⟨w,d⟩)
    (bw : ViewPair.traverse ⟨a,i⟩ ⟨b,k⟩ ⟨d,z⟩) :
    (w.a → ¬z.prevBC → (d.c → u.b) ∧ (d.b → i.b)) ∧
    (w.d → ¬z.prevAD → (d.b → u.b) ∧ (d.c → i.b)) := by
  have l := fw.2.1.2.1
  have m := fw.2.2.2.2.1
  have n := bw.2.1.2.1
  have p := bw.2.2.2.2.1
  clear fw bw
  simp only [exclude,solo,across,prevAD,prevBC,prevA,prevC,good,Frame.ad,Frame.bc,ac,bd] at *
  grind only
end Xinghan.Joint
