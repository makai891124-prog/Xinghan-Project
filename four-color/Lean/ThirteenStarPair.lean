import ThirteenStarTotal

/-!
# 两个方向放到同一个出现位置上

正贡献可以沿 A 或 D、B、A 或 D 读，也可沿 A 或 D、B、C 读。
在出发列上反换 B 和 C，两边不可能同时按这个方向贡献。
-/

namespace Xinghan.Joint

open Classical

variable {x y z : ViewPair} {u v w : Frame}


variable {a b c : ViewPair} {p q : Int}

def ViewPair.paired (x y z a b c : ViewPair) :=
  x.now.exchanged a.now ∧ y.now.exchanged b.now ∧ z.now.exchanged c.now

theorem ViewPair.apart (h : x.paired y z a b c)
    (l : x.around y z p) (m : a.around b c q) : False := by
  simp only [paired,around,aim,Frame.exchanged,Frame.fixedAD,Frame.la,Frame.lb,
    Frame.lc,Frame.ld,Frame.good,Frame.ad,Frame.bc] at *
  grind only

theorem Frame.exchanged_flip {u v : Frame} (e : u.exchanged v) : v.exchanged u := by
  simp only [exchanged,good,ad,bc] at *
  grind only

theorem ViewPair.paired_flip (h : x.paired y z a b c) : a.paired b c x y z :=
  ⟨Frame.exchanged_flip h.1,Frame.exchanged_flip h.2.1,Frame.exchanged_flip h.2.2⟩

theorem ViewPair.signed_pair (h : x.paired y z a b c)
    (l : x.sixLaw y z p) (m : a.sixLaw b c q) :
    -2 ≤ p+q ∧ p+q ≤ 2 ∧
    (p+q = 2 → (p = 2 ∧ q = 0) ∨ (p = 0 ∧ q = 2)) ∧
    (p+q = -2 → (p = -2 ∧ q = 0) ∨ (p = 0 ∧ q = -2)) := by
  have plus (s : 0 < p) (t : 0 < q) : False := apart h (l.2.2.1 s) (m.2.2.1 t)
  have turn : y.paired x z b a c := ⟨h.2.1,h.1,h.2.2⟩
  have minus (s : p < 0) (t : q < 0) : False := apart turn (l.2.2.2 s) (m.2.2.2 t)
  unfold sixLaw at l m
  grind only

theorem ViewPair.first_full (h : x.paired y z a b c)
    (l : x.sixLaw y z p) (m : a.sixLaw b c q)
    (blue : x.now.lb) (before : z.now.ad) (full : p+q = 2) :
    p = 2 ∧ q = 0 ∧ x.contact := by
  rcases (signed_pair h l m).2.2.1 full with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have pos := l.2.2.1 (by decide)
    refine ⟨rfl,rfl,blue.1,?_⟩
    have g := h.1.1
    have u := h.2.2.1
    change x.mid.rootD
    simp only [around,aim,Frame.fixedAD,Frame.lb,Frame.la,Frame.lc,Frame.ld,
      Frame.good,Frame.ad,Frame.bc] at pos g u blue before
    grind only
  have pos := m.2.2.1 (by decide)
  simp only [paired,around,aim,Frame.exchanged,Frame.fixedAD,Frame.la,Frame.lb,
    Frame.lc,Frame.ld,Frame.good,Frame.ad,Frame.bc] at h pos before blue
  grind only

theorem ViewPair.fixed_outer (h : x.paired y z a b c)
    (l : x.sixLaw y z p) (m : a.sixLaw b c q)
    (ad : x.now.ad) (outer : ¬ x.now.side) (pos : 0 < p+q) : x.now.fixedAD := by
  have step : x.around y z p ∨ a.around b c q := by
    by_cases k : 0 < p
    · exact .inl (l.2.2.1 k)
    exact .inr (m.2.2.1 (by omega))
  have e := h.1
  simp only [around,aim,Frame.exchanged,Frame.fixedAD,Frame.la,Frame.lb,
    Frame.lc,Frame.ld,Frame.good,Frame.ad,Frame.bc] at e step ad ⊢
  grind only

end Xinghan.Joint
