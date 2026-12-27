import ThirteenInnerSide

/-! 在模五的读数上叠加 P 的奇偶标记。拆开权值后仍按同一条边反向抵消。 -/

namespace Xinghan.Joint

open Classical

noncomputable def Frame.testA (x : Frame) (i t : Int) := unitOf (x.la ∧ i = t)

noncomputable def Frame.testAD (x y : Frame) (i j t : Int) :=
  unitOf (x.transAD y ∧ i = t) - unitOf (y.transAD x ∧ j = t)

noncomputable def Frame.shiftedAD (x y : Frame) (i j t : Int) :=
  x.testAD y i j t + (y.testA j t - x.testA i t)

noncomputable def Frame.page (x : Frame) (i t : Int) : Int :=
  unitOf (¬ x.freeAD ∧ (x.fifth - i) % 2 = t)

variable {x y : Frame}

theorem Frame.test_skew (x y : Frame) (i j t : Int) :
    x.testAD y i j t = -y.testAD x j i t := by
  unfold testAD
  omega

theorem Frame.free_shift (u : x.la → y.ld) (v : y.la → x.ld) (i j t : Int) :
    x.shiftedAD y i j t = 0 := by
  simp only [shiftedAD,testAD,testA,unitOf,transAD] at *
  grind only

theorem Frame.shift_split (l : x.la → ¬y.la) (i j t : Int) :
    x.shiftedAD y i j t =
      if x.la then (if i = t then unitOf y.ld - 1 else 0)
      else if y.la then (if j = t then 1 - unitOf x.ld else 0) else 0 := by
  simp only [shiftedAD,testAD,testA,unitOf,transAD] at *
  grind only

theorem ViewPair.OnArc.casesAD {u v w : ViewPair} (h : u.OnArc v w)
    (a : ¬u.mid.gateBC) (b : ¬v.mid.gateBC) (i j t : Int) :
    u.mid.shiftedAD v.mid i j t =
      if u.mid.gradient v.mid = 1 then unitOf (j = t)
      else if u.mid.gradient v.mid = -1 then -unitOf (i = t) else 0 := by
  rw [h.balance_AD a b]
  have z := h.tri.1.2.1.2.1
  clear h
  have r : u.mid.la → ¬v.mid.la := fun x y =>
    x.2.1 ((z.1 (.inl x.1) (.inl y.1)).2.mpr y.1)
  rw [Frame.shift_split r]
  simp only [Frame.deltaAD,Frame.transAD,unitOf]
  grind only

theorem page_balance {p q w i j t : Int} (hp : 0 ≤ p ∧ p < 5)
    (hq : 0 ≤ q ∧ q < 5) (step : OneTick (5*w + q - p)) (m : OneTick (i-j))
    (bi : i = 0 ∨ i = 1) (bj : j = 0 ∨ j = 1) (bt : t = 0 ∨ t = 1) :
    2 * (if w = 1 then unitOf (j = t) else if w = -1 then -unitOf (i = t) else 0) =
      w + (unitOf ((q-j)%2 = t) - unitOf ((p-i)%2 = t)) := by
  unfold OneTick at step m
  unfold unitOf
  grind only

end Xinghan.Joint
