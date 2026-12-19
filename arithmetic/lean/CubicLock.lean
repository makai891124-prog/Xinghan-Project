import Mathlib

namespace Xinghan.Cubic
set_option maxHeartbeats 1800000

/-- An integer approximating the next scale is forced to be zero. -/
theorem round_step {u v w t m e b : ℝ} (k : ℤ)
    (ht : 1 ≤ t) (hm : 1 ≤ m) (he : 0 ≤ e)
    (hsmall : 100*t*m*e < 1) (hw : 0 ≤ w)
    (hlo : w ≤ v) (hhi : v ≤ 12*t*m*u)
    (hbase : |b| *u ≤ 4*e) (herr : |b*v-k| ≤ 4*e) :
    k = 0 ∧ |b| *w ≤ 4*e := by
  have ht' : 0 ≤ t := by linarith
  have hm' : 0 ≤ m := by linarith
  have hv : 0 ≤ v := hw.trans hlo
  have h1 : |b*v| ≤ 48*t*m*e := by
    rw [abs_mul,abs_of_nonneg hv]
    calc
      _ ≤ |b| * (12*t*m*u) := by gcongr
      _ = 12*t*m*(|b| *u) := by ring
      _ ≤ 12*t*m*(4*e) := by gcongr
      _ = _ := by ring
  have h2 : 4*e ≤ 4*t*m*e := by
    calc
      _ = 4*1*1*e := by ring
      _ ≤ _ := by gcongr
  have hh : |(k:ℝ)| < 1 := by
    have hk : 0 ≤ t*m*e := by positivity
    have h3 : |(k:ℝ)| ≤ |b*v| + |b*v-k| := by
      simpa using abs_sub_le (0:ℝ) (b*v) (k:ℝ)
    linarith only [hk,h3,h1,h2,herr,hsmall]
  have hk : k = 0 := by
    rw [abs_lt] at hh
    have ha : (-1:ℤ) < k := by exact_mod_cast hh.1
    have hb : k < (1:ℤ) := by exact_mod_cast hh.2
    omega
  refine ⟨hk,?_⟩
  rw [hk,Int.cast_zero,sub_zero,abs_mul,abs_of_nonneg hv] at herr
  exact (mul_le_mul_of_nonneg_left hlo (abs_nonneg _)).trans herr

def tri {R : Type*} [CommRing R] (x y z : R) := (y-x)*(z-x)*(z-y)

def van {R : Type*} [CommRing R] (x y z w : R) := tri x y z * (w-x)*(w-y)*(w-z)

def top {R : Type*} [CommRing R] (x y z w a b c d : R) :=
  tri x y z*d - tri x y w*c + tri x z w*b - tri y z w*a

def sec {R : Type*} [CommRing R] (x y z a b c : R) :=
  (z-y)*a - (z-x)*b + (y-x)*c

theorem init_identity (x y z w a b c d t : ℝ) :
    van x y z w * t - top x y z w a b c d =
    top x y z w (t*x^3-a) (t*y^3-b) (t*z^3-c) (t*w^3-d) := by
  unfold van top tri
  ring

theorem sec_identity (x y z a b c t : ℝ) :
    t * (tri x y z * (x+y+z)) - sec x y z a b c =
    sec x y z (t*x^3-a) (t*y^3-b) (t*z^3-c) := by
  unfold sec tri
  ring

theorem tri_le {x y z t : ℝ} (h : x ≤ y) (i : y ≤ z) (l : z-x ≤ t) :
    0 ≤ tri x y z ∧ tri x y z ≤ t^3 := by
  have a : 0 ≤ y-x := by linarith
  have b : 0 ≤ z-x := by linarith
  have c : 0 ≤ z-y := by linarith
  unfold tri
  refine ⟨by positivity,?_⟩
  rw [show t^3=t*t*t by ring]
  have ht : 0 ≤ t := b.trans l
  gcongr <;> linarith

theorem lin_abs {u v c d : ℝ} (h : |u| ≤ c) (i : |v| ≤ d) :
    |u-v| ≤ c+d := (abs_sub _ _).trans (add_le_add h i)

theorem pair_abs {u v c d : ℝ} (h : 0 ≤ u ∧ u ≤ c) (i : |v| ≤ d) :
    |u*v| ≤ c*d := by
  rw [abs_mul,abs_of_nonneg h.1]
  exact mul_le_mul h.2 i (abs_nonneg _) (h.1.trans h.2)

theorem top_bound {x y z w t a b c d r : ℝ}
    (hxy : x ≤ y) (hyz : y ≤ z) (hzw : z ≤ w) (hs : w-x ≤ t)
    (ha : |a| ≤ r) (hb : |b| ≤ r) (hc : |c| ≤ r) (hd : |d| ≤ r) :
    |top x y z w a b c d| ≤ 4*t^3*r := by
  have h0 := pair_abs (tri_le hxy hyz (by linarith : z-x ≤ t)) hd
  have h1 := pair_abs (tri_le hxy (hyz.trans hzw) hs) hc
  have h2 := pair_abs (tri_le (hxy.trans hyz) hzw hs) hb
  have h3 := pair_abs (tri_le hyz hzw (by linarith : w-y ≤ t)) ha
  unfold top
  rw [show ∀ a b c d : ℝ, a-b+c-d=(a-b)-(d-c) by intros; ring]
  convert lin_abs (lin_abs h0 h1) (lin_abs h3 h2) using 1
  ring

theorem sec_bound {x y z t a b c r : ℝ}
    (hxy : x ≤ y) (hyz : y ≤ z) (hs : z-x ≤ t)
    (ha : |a| ≤ r) (hb : |b| ≤ r) (hc : |c| ≤ r) :
    |sec x y z a b c| ≤ 3*t*r := by
  have h0 := pair_abs (show 0 ≤ z-y ∧ z-y ≤ t by constructor <;> linarith) ha
  have h1 := pair_abs (show 0 ≤ z-x ∧ z-x ≤ t by constructor <;> linarith) hb
  have h2 := pair_abs (show 0 ≤ y-x ∧ y-x ≤ t by constructor <;> linarith) hc
  unfold sec
  exact (abs_add_le _ _).trans ((add_le_add (lin_abs h0 h1) h2).trans_eq (by ring))

theorem cast_van (x y z w : ℤ) :
    ((van x y z w : ℤ) : ℝ) = van (x:ℝ) (y:ℝ) (z:ℝ) (w:ℝ) := by
  unfold van tri
  push_cast
  rfl

theorem cast_top (x y z w a b c d : ℤ) :
    ((top x y z w a b c d : ℤ) : ℝ) =
      top (x:ℝ) (y:ℝ) (z:ℝ) (w:ℝ) (a:ℝ) (b:ℝ) (c:ℝ) (d:ℝ) := by
  unfold top tri
  push_cast
  rfl

theorem cast_sec (x y z a b c : ℤ) :
    ((sec x y z a b c : ℤ) : ℝ) =
      sec (x:ℝ) (y:ℝ) (z:ℝ) (a:ℝ) (b:ℝ) (c:ℝ) := by
  unfold sec
  push_cast
  rfl

/-- The second difference, first difference and value lock successively. -/
theorem descend {x y z a b c : ℤ} {m t r l : ℝ}
    (ht : 1 ≤ t) (hm : 1 ≤ m) (hr : 0 ≤ r)
    (hsmall : 100*t*m*(t^7*r) < 1)
    (hx : m ≤ (x:ℝ)) (hxy : 1 ≤ (y:ℝ)-x) (hyz : 1 ≤ (z:ℝ)-y)
    (hz : (z:ℝ) ≤ 2*m) (hspan : (z:ℝ)-x ≤ t)
    (hinit : |l| ≤ 4*t^3*r)
    (ha : |l*(x:ℝ)^3-a| ≤ t^6*r) (hb : |l*(y:ℝ)^3-b| ≤ t^6*r)
    (hc : |l*(z:ℝ)^3-c| ≤ t^6*r) : a = 0 := by
  have hm0 : 0 ≤ m := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hxy' : (x:ℝ) ≤ y := by linarith
  have hyz' : (y:ℝ) ≤ z := by linarith
  have hx0 : (0:ℝ) ≤ x := by linarith
  have hy0 : (0:ℝ) ≤ y := by linarith
  have hp : 0 ≤ ((y:ℝ)-x)*((z:ℝ)-x) := mul_nonneg (by linarith) (by linarith)
  have htr : 1 ≤ tri (x:ℝ) (y:ℝ) (z:ℝ) := by
    unfold tri
    calc
      _ = (1:ℝ)*1*1 := by ring
      _ ≤ _ := by gcongr; linarith
  have htu : tri (x:ℝ) (y:ℝ) (z:ℝ) ≤ t^3 := (tri_le hxy' hyz' hspan).2
  have ht6 : t^6 ≤ t^7 := by gcongr; norm_num
  let u := tri (x:ℝ) (y:ℝ) (z:ℝ)*((x:ℝ)+y+z)
  have hu1 : m ≤ u := by
    unfold u
    calc
      _ = 1*m := by ring
      _ ≤ _ := by gcongr; linarith
  have hu2 : u ≤ 12*t*m*(t^2) := by
    unfold u
    calc
      _ ≤ t^3*(6*m) := by gcongr <;> linarith
      _ ≤ 12*t*m*(t^2) := by nlinarith only [show 0 ≤ t^3*m by positivity]
  have hu3 : |l*u-(sec x y z a b c:ℤ)| ≤ 4*(t^7*r) := by
    unfold u
    rw [cast_sec,sec_identity]
    refine (sec_bound hxy' hyz' hspan ha hb hc).trans ?_
    nlinarith only [show 0 ≤ t^7*r by positivity]
  have hinit' : |l| * t^2 ≤ 4*(t^7*r) := by
    calc
      _ ≤ 4*t^3*r * t^2 := by gcongr
      _ = 4*(t^5*r) := by ring
      _ ≤ _ := by gcongr; norm_num
  have h1 := (round_step (sec x y z a b c) ht hm (by positivity) hsmall
    hm0 hu1 hu2 hinit' hu3).2
  let v := (y:ℝ)^3-(x:ℝ)^3
  have hv : v = ((y:ℝ)-x)*((y:ℝ)^2+y*x+(x:ℝ)^2) := by unfold v; ring
  have hv1 : m^2 ≤ v := by
    rw [hv]
    calc
      _ = 1*m^2 := by ring
      _ ≤ _ := by
        apply mul_le_mul hxy _ (by positivity) (by linarith)
        nlinarith
  have hv2 : v ≤ 12*t*m*m := by
    rw [hv]
    calc
      _ ≤ t*((2*m)^2+2*m*(2*m)+(2*m)^2) := by gcongr <;> linarith
      _ = _ := by ring
  have hv3 : |l*v-((b-a:ℤ):ℝ)| ≤ 4*(t^7*r) := by
    unfold v
    rw [Int.cast_sub,show l*((y:ℝ)^3-(x:ℝ)^3)-(b-a) =
      (l*(y:ℝ)^3-b)-(l*(x:ℝ)^3-a) by ring]
    refine (lin_abs hb ha).trans ?_
    nlinarith only [ht6,hr,show 0 ≤ t^7*r by positivity]
  have h2 := (round_step (b-a) ht hm (by positivity) hsmall
    (by positivity) hv1 hv2 h1 hv3).2
  have hx3 : (x:ℝ)^3 ≤ 12*t*m*m^2 := by
    calc
      _ ≤ (2*m)^3 := by gcongr; linarith
      _ ≤ 12*1*m*m^2 := by nlinarith only [show 0 ≤ m^3 by positivity]
      _ ≤ _ := by gcongr
  exact (round_step a ht hm (by positivity) hsmall
    (show (0:ℝ) ≤ 0 by norm_num) (by positivity) hx3 h2
    (ha.trans (by nlinarith only [ht6,hr,show 0 ≤ t^7*r by positivity]))).1

/-- Four nearby integer cubes resonating with the same frequency
force a rational approximation with denominator at most t^6. -/
theorem four_point {x y z w a b c d : ℤ} {m t r f : ℝ}
    (ht : 1 ≤ t) (hm : 1 ≤ m) (hr : 0 ≤ r)
    (hsmall : 100*t*m*(t^7*r) < 1)
    (hx : m ≤ (x:ℝ)) (hxy : 1 ≤ (y:ℝ)-x) (hyz : 1 ≤ (z:ℝ)-y)
    (hzw : 1 ≤ (w:ℝ)-z) (hw : (w:ℝ) ≤ 2*m) (hs : (w:ℝ)-x ≤ t)
    (ha : |f*(x:ℝ)^3-a| ≤ r) (hb : |f*(y:ℝ)^3-b| ≤ r)
    (hc : |f*(z:ℝ)^3-c| ≤ r) (hd : |f*(w:ℝ)^3-d| ≤ r) :
    ∃ D A : ℤ, 0 < D ∧ (D:ℝ) ≤ t^6 ∧ |(D:ℝ)*f-A| * m^3 ≤ (D:ℝ)*r := by
  have ht0 : 0 ≤ t := by linarith
  have hm0 : 0 ≤ m := by linarith
  have hxy' : (x:ℝ) ≤ y := by linarith
  have hyz' : (y:ℝ) ≤ z := by linarith
  have hzw' : (z:ℝ) ≤ w := by linarith
  let D := van x y z w
  let A := top x y z w a b c d
  have hD : 0 < D := by
    unfold D van tri
    have h1 : x < y := by exact_mod_cast (show (x:ℝ) < y by linarith)
    have h2 : y < z := by exact_mod_cast (show (y:ℝ) < z by linarith)
    have h3 : z < w := by exact_mod_cast (show (z:ℝ) < w by linarith)
    repeat' first | apply mul_pos | omega
  have hD' : (0:ℝ) ≤ D := by exact_mod_cast hD.le
  have hDt : (D:ℝ) ≤ t^6 := by
    unfold D
    rw [cast_van]
    unfold van
    have h1 := (tri_le hxy' hyz' (by linarith : (z:ℝ)-x ≤ t)).2
    rw [show t^6 = t^3*t*t*t by ring]
    gcongr <;> linarith
  let l := (D:ℝ)*f-A
  have hinit : |l| ≤ 4*t^3*r := by
    unfold l D A
    rw [cast_van,cast_top,init_identity]
    exact top_bound hxy' hyz' hzw' hs ha hb hc hd
  let n (i j : ℤ) := D*j-A*i^3
  have herr (i j : ℤ) (h : |f*(i:ℝ)^3-j| ≤ r) :
      |l*(i:ℝ)^3-n i j| ≤ (D:ℝ)*r := by
    unfold l n
    push_cast
    rw [show ((D:ℝ)*f-A)*i^3-(D*j-A*i^3) = D*(f*(i:ℝ)^3-j) by ring,
      abs_mul,abs_of_nonneg hD']
    exact mul_le_mul_of_nonneg_left h hD'
  have he := mul_le_mul_of_nonneg_right hDt hr
  have hzero : n x a = 0 := descend ht hm hr hsmall hx hxy hyz (by linarith)
    (by linarith) hinit ((herr x a ha).trans he) ((herr y b hb).trans he)
    ((herr z c hc).trans he)
  have hfinal := herr x a ha
  rw [hzero,Int.cast_zero,sub_zero,abs_mul,abs_of_nonneg
    (show 0 ≤ (x:ℝ)^3 by have : 0 ≤ (x:ℝ) := hm0.trans hx; positivity)] at hfinal
  refine ⟨D,A,hD,hDt,?_⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 hx 3) (abs_nonneg _)).trans hfinal

end Xinghan.Cubic
