import ThirteenFanLast

/-! 六格只保留“读到 A”这个整数指标。 -/

namespace Xinghan.Joint

open Xinghan.Shadow (Ink)
open Xinghan.Shadow.Ink

def isA (c : Ink) : Int := if c = A then 1 else 0

theorem isA_range (c : Ink) : 0 ≤ isA c ∧ isA c ≤ 1 := by
  unfold isA
  split <;> omega

theorem TwoInks.complement {v i k : Ink} (pair : TwoInks v i k) (ne : v ≠ A) :
    isA i + isA k = 1 := by
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [isA,ne]

def ReadA (k value : Int) :=
  (k % 6 = 2 → value = 1) ∧ (k % 6 = 4 → value = 0)

def ReadD (k value : Int) :=
  (k % 6 = 0 → value = 1) ∧ (k % 6 = 4 → value = 0)

structure SixRead (n s y a b e w d : Int) : Prop where
  even : n % 2 = 0
  insideA : a + b = 1
  insideD : d + w = 1
  yRead : ReadA n y
  dRead : ReadD (n+s) d
  aRead : ReadA (n+2*s) a
  wRead : ReadD (n+3*s) w
  bRead : ReadA (n+4*s) b
  eRead : ReadD (n+5*s) e

variable {n m y a b e w d z i j l o h : Int}

/-- 正向的两个内部指标之和等于首格模六余数的一半。 -/
theorem SixRead.forward (t : SixRead n 2 y a b e w d) :
    2 * (a + d) = n % 6 := by
  obtain ⟨_,_,_,_,r,p,s,q,_⟩ := t
  unfold ReadA ReadD at *
  omega

/-- 反向的和恒为一。 -/
theorem SixRead.backward (t : SixRead n (-2) y a b e w d) :
    a + d = 1 := by
  obtain ⟨_,_,_,_,r,p,s,q,_⟩ := t
  unfold ReadA ReadD at *
  omega

theorem SixRead.center (t : SixRead n 2 y a b e w d) (sum : a + d = 1) :
    y = 1 ∧ e = 1 ∧ a = 1 ∧ d = 0 := by
  have value := t.forward
  obtain ⟨_,_,_,r,s,_,_,q,k⟩ := t
  unfold ReadA ReadD at *
  omega

theorem SixRead.not_both (t : SixRead n (-2) y a b e w d) (aa : a = 0) :
    ¬ (y = 0 ∧ e = 0) := by
  obtain ⟨_,_,_,r,_,p,_,_,k⟩ := t
  unfold ReadA ReadD at *
  omega

theorem six_read_impossible (f : SixRead n 2 y a b e w d)
    (r : SixRead m (-2) z i j l o h)
    (y' : y + z = 1) (e' : e + l = 1) (a' : a + i = 1) (d' : d + h = 1) : False := by
  have s := r.backward
  obtain ⟨u,v,g,_⟩ := f.center (by omega)
  exact r.not_both (by omega) ⟨by omega,by omega⟩

end Xinghan.Joint
