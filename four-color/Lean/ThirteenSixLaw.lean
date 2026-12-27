import ThirteenSixInner

/-! 把一个面上的正负和取等条件都留在原来的三个点上。 -/

namespace Xinghan.Joint

open Classical

variable {x y z : ViewPair} {u v w : Frame}


def ViewPair.aim (x y z : ViewPair) (n : Int) :=
  x.now.fixedAD ∧ y.now.lb ∧ (z.now.fixedAD ∨ z.now.lc) ∧
    (n = 2 → y.mid.rootD)

def ViewPair.around (x y z : ViewPair) (n : Int) :=
  x.aim y z n ∨ y.aim z x n ∨ z.aim x y n

def ViewPair.sixLaw (x y z : ViewPair) (n : Int) :=
  -2 ≤ n ∧ n ≤ 2 ∧ (0 < n → x.around y z n) ∧ (n < 0 → y.around x z (-n))

theorem ViewPair.six_zero (x y z : ViewPair) : x.sixLaw y z 0 :=
  ⟨by decide,by decide,by omega,by omega⟩

theorem ViewPair.six_rot (k : y.sixLaw z x (y.six z x)) : x.sixLaw y z (x.six y z) := by
  rw [six_rotate x y z]
  unfold sixLaw around at *
  grind only

theorem ViewPair.six_swap (k : y.sixLaw x z (y.six x z)) : x.sixLaw y z (x.six y z) := by
  rw [six_turn x y z]
  obtain ⟨a,b,c,d⟩ := k
  refine ⟨by omega,by omega,fun l => d (by omega),?_⟩
  intro lt
  rw [Int.neg_neg]
  exact c (by omega)

theorem ViewPair.six_free (h : x.patch y z)
    (a : x.now.ad) (b : y.now.ad) (c : z.now.bc)
    (no : ¬x.now.fixedAD) : x.six y z = 0 := by
  have both : x.now.a ∧ x.now.d := by
    have g := h.1.2.2.1
    simp only [Frame.fixedAD,Frame.ad,Frame.la,Frame.ld] at *
    grind only
  have other := h.2.2.2.1.1.1 a b
  rw [six_outer h a b c]
  have no' : ¬y.now.fixedAD := by
    simp only [Frame.fixedAD,Frame.la,Frame.ld]
    grind only
  have stop {x y : ViewPair} (hx : x.outside) (hy : y.outside) (ad : x.now.ad)
      (m : ¬ x.now.fixedAD) : ¬ x.localMark y := by
    intro k
    have := mark_out hx hy k
    have := hx.1.mp ad
    unfold Frame.fixedAD at m
    grind only
  simp [unitOf,stop h.1 h.2.1 a no,stop h.2.1 h.1 b no',rise,no,no']

theorem ViewPair.outer_pair (h : x.patch y z) (a : x.now.la) (d : y.now.ld)
    (c : z.now.bc) : x.sixLaw y z (x.six y z) := by
  have unique := h.2.2.1.2.2.2
  rcases c with b|k
  · have v : z.now.lb := ⟨b,fun t => unique ⟨b,t⟩⟩
    obtain ⟨l,r,top⟩ := adb h a d v
    refine ⟨l,r,fun _ => .inr (.inl ⟨.inr d,v,.inl (.inl a),fun eq => top (.inl eq)⟩),?_⟩
    exact fun _ => .inr (.inl ⟨.inl a,v,.inl (.inr d),fun eq => top (.inr (by omega))⟩)
  rw [adc h a d ⟨k,fun t => unique ⟨t,k⟩⟩]
  exact six_zero _ _ _

theorem ViewPair.outer_law (h : x.patch y z)
    (a : x.now.ad) (b : y.now.ad) (c : z.now.bc) :
    x.sixLaw y z (x.six y z) := by
  have eq := h.2.2.2.1.1.1 a b
  have n := h.2.1.2.2.1
  by_cases fixed : x.now.fixedAD
  · rcases fixed with ka|kd
    · exact outer_pair h ka ⟨eq.1.mp ka.1,mt eq.2.mpr ka.2.1,n⟩ c
    exact six_swap (outer_pair (patch_turn h)
      ⟨eq.2.mp kd.1,mt eq.1.mpr kd.2.1,n⟩ kd c)
  rw [six_free h a b c fixed]
  exact six_zero _ _ _

theorem ViewPair.inner_law (h : x.patch y z)
    (a : x.now.ad) (b : y.now.bc) (c : z.now.bc) :
    x.sixLaw y z (x.six y z) := by
  by_cases fixed : x.now.fixedAD
  · have forward {x y z : ViewPair} (k : x.patch y z) (m : x.now.fixedAD)
        (hy : y.now.lb) (hz : z.now.lc) : x.sixLaw y z (x.six y z) := by
      obtain ⟨l,r,u⟩ := six_bc k m hy hz
      exact ⟨by omega,r,fun _ => .inl ⟨m,hy,.inr hz,u⟩,by omega⟩
    have t := h.2.2.2.1.2.1.2.1 b c
    have v := h.2.1.2.2.2
    rcases b with hy|hy
    · have e : ¬y.now.c := fun m => v ⟨hy,m⟩
      exact forward h fixed ⟨hy,e⟩ ⟨t.1.mp hy,mt t.2.mpr e⟩
    have e : ¬ y.now.b := fun m => v ⟨m,hy⟩
    exact six_swap (six_rot (forward (patch_rotate (patch_turn h)) fixed
      ⟨t.2.mp hy,mt t.1.mpr e⟩ ⟨hy,e⟩))
  have zero : x.six y z = 0 := by simp [six_inner h a b c,rise,fixed]
  rw [zero]
  exact six_zero _ _ _

theorem ViewPair.six_law (h : x.patch y z) : x.sixLaw y z (x.six y z) := by
  have sort {x y z : ViewPair} (k : x.patch y z) (a : x.now.ad) (c : z.now.bc) :
      x.sixLaw y z (x.six y z) := by
    by_cases b : y.now.ad
    · exact outer_law k a b c
    exact inner_law k a (not_not.mp (mt k.2.1.1.mpr b)) c
  have e := h.2.2.2.1.2.2.2
  have hx := h.1.1
  have hy := h.2.1.1
  have hz := h.2.2.1.1
  have orders : (x.now.ad ∧ z.now.bc) ∨ (y.now.ad ∧ x.now.bc) ∨ (z.now.ad ∧ y.now.bc) := by
    unfold Frame.mixed at e
    unfold Frame.good at hx hy hz
    grind only
  rcases orders with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact sort h a b
  · exact six_rot (sort (patch_rotate h) a b)
  exact six_rot (six_rot (sort (patch_rotate (patch_rotate h)) a b))

end Xinghan.Joint
