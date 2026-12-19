import Mathlib

namespace Xinghan.CrossPair
set_option maxHeartbeats 1800000

-- a,b are single-axis coefficients, ab denotes an independently priced column.
def two (a b ab : ℝ) := 1+a+b+ab
def three (a b c ab ac bc : ℝ) := 1+a+b+c+ab+ac+bc
def four (a b h k ab ah ak : ℝ) := 1+a+b+h+k+ab+ah+ak
def five (a b c d e ab ac ad ae bc bd be cd ce de : ℝ) :=
  1+a+b+c+d+e+ab+ac+ad+ae+bc+bd+be+cd+ce+de
def transfer (a b ab : ℝ) := 1+a-b-ab

theorem block (a b h k ab ah ak : ℝ) :
    two a h ah + two a k ak - four a b h k ab ah ak = transfer a b ab := by
  unfold two four transfer
  ring

theorem pin (a b ab : ℝ) :
    transfer a b ab + two a b ab = 2*(1+a) := by
  unfold transfer two
  ring

theorem block_lower (a b h k ab ah ak : ℝ) :
    2/5*transfer a b ab-3/25 ≤
    (two a h ah)^2+(two a k ak)^2+(four a b h k ab ah ak)^2 := by
  rw [← block a b h k ab ah ak]
  linarith [sq_nonneg (two a h ah-1/5),sq_nonneg (two a k ak-1/5),
    sq_nonneg (four a b h k ab ah ak+1/5)]

theorem one_block (a b h k ab ah ak : ℝ) :
    (transfer a b ab)^2 ≤ 3*((two a h ah)^2+(two a k ak)^2+(four a b h k ab ah ak)^2) := by
  rw [← block a b h k ab ah ak]
  linarith [sq_nonneg (two a h ah-two a k ak),sq_nonneg (two a h ah+four a b h k ab ah ak),
    sq_nonneg (two a k ak+four a b h k ab ah ak)]

theorem fortyseven_identity (a b c d e f ab ac ad ae bc bd be cd ce de ef : ℝ) :
    2*five a b c d e ab ac ad ae bc bd be cd ce de
      - 2*three a b d ab ad bd - 2*two a e ae - 2*two b e be
      - two c e ce + 3*two e f ef
      + 2*transfer a c ac + 2*transfer b c bc + 2*transfer c d cd
      + transfer c e ce + 2*transfer d e de + 3*transfer e f ef = 10 := by
  unfold five three two transfer
  ring

noncomputable def charge (t r s u v z x y j k l m : ℝ) :=
    t^2 + 2*r^2 + 2*s^2 + 2*u^2 + v^2 + 3*z^2
      + (2*x^2+2*y^2+2*j^2+k^2+2*l^2+3*m^2)/3

theorem charge_bound (t r s u v z x y j k l m : ℝ)
    (h : 2*t-2*r-2*s-2*u-v+3*z+2*x+2*y+2*j+k+2*l+3*m=10) :
    2 ≤ charge t r s u v z x y j k l m := by
  unfold charge
  linarith [sq_nonneg (t-2/5),sq_nonneg (r+1/5),sq_nonneg (s+1/5),sq_nonneg (u+1/5),
    sq_nonneg (v+1/5),sq_nonneg (z-1/5),sq_nonneg (x-3/5),sq_nonneg (y-3/5),
    sq_nonneg (j-3/5),sq_nonneg (k-3/5),sq_nonneg (l-3/5),sq_nonneg (m-3/5)]

theorem fortyseven_energy (a b c d e f ab ac ad ae bc bd be cd ce de ef : ℝ) :
    2 ≤ charge (five a b c d e ab ac ad ae bc bd be cd ce de)
      (three a b d ab ad bd) (two a e ae) (two b e be) (two c e ce) (two e f ef)
      (transfer a c ac) (transfer b c bc) (transfer c d cd)
      (transfer c e ce) (transfer d e de) (transfer e f ef) :=
  charge_bound _ _ _ _ _ _ _ _ _ _ _ _ (fortyseven_identity ..)

theorem attained :
    charge (five (-3/5) (-3/5) (-4/5) (-1) (-3/5) 1 (3/5) 0 0 (3/5) 0 0 (3/5) (1/5) 0)
      (three (-3/5) (-3/5) (-1) 1 0 0) (two (-3/5) (-3/5) 0) (two (-3/5) (-3/5) 0)
      (two (-4/5) (-3/5) (1/5)) (two (-3/5) (-1/5) 0)
      (transfer (-3/5) (-4/5) (3/5)) (transfer (-3/5) (-4/5) (3/5))
      (transfer (-4/5) (-1) (3/5)) (transfer (-4/5) (-3/5) (1/5))
      (transfer (-1) (-3/5) 0) (transfer (-3/5) (-1/5) 0) = 2 := by
  norm_num [charge, five, three, two, transfer]

theorem realize_block (a b ab : ℝ) (h : transfer a b ab = 3/5) :
    ∃ t : ℝ, two a t 0=1/5 ∧ four a b t t ab 0 0= -1/5 := by
  refine ⟨-4/5-a,?_,?_⟩
  · unfold two
    ring
  · unfold four
    unfold transfer at h
    linarith

theorem family_trial :
    five (-3/5) (-3/5) (-4/5) (-1) (-3/5) 1 (3/5) 0 0 (3/5) 0 0 (3/5) (1/5) 0=2/5 ∧
    three (-3/5) (-3/5) (-1) 1 0 0 = -1/5 ∧ two (-3/5) (-3/5) 0 = -1/5 ∧
    two (-4/5) (-3/5) (1/5) = -1/5 ∧ two (-3/5) (-1/5) 0=1/5 ∧
    transfer (-3/5) (-4/5) (3/5) = 3/5 ∧ transfer (-4/5) (-1) (3/5) = 3/5 ∧
    transfer (-4/5) (-3/5) (1/5) = 3/5 ∧ transfer (-1) (-3/5) 0=3/5 ∧
    transfer (-3/5) (-1/5) 0=3/5 := by
  norm_num [five,three,two,transfer]

theorem uniform_aux (a b ab h k : ℝ) (ht : transfer a b ab = 3/5) :
    two a h (-4/5-a-h)=1/5 ∧ two a k (-4/5-a-k)=1/5 ∧
      four a b h k ab (-4/5-a-h) (-4/5-a-k) = -1/5 := by
  unfold transfer at ht
  unfold two four
  refine ⟨by ring,by ring,?_⟩
  linarith

theorem minimum_rows (m t : ℕ) (hu : t ≤ 1) (h : 2 ≤ ((m:ℝ)+3*t)/25) :
    47 ≤ m ∧ (m = 47 → t = 1) := by
  have h' : (50:ℝ) ≤ m+3*t := by linarith
  have h'' : 50 ≤ m+3*t := by exact_mod_cast h'
  omega

theorem balanced (r s u v z x y j k l m : ℝ)
    (hd : r = 2) (ha : x = 2) (hb : y = 2) (hc : j = 2) (he : l = 2)
    (hs : s = 2) (hu : u = 2) (hce : v+k=2) (hef : z=m)
    (cc : 2-v-x-y+j+k = 0)
    (ee : 2-s-u-v+z-k-l+m = 0) :
    v = 1 ∧ k = 1 ∧ z = 3 ∧ m = 3 ∧ r+s+u+v+z=10 ∧ x+y+j+k+l+m=12 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

end Xinghan.CrossPair
