import Mathlib

namespace Xinghan.Bridge
noncomputable section

def slack (t d : ℝ) := 2 / (t-d) * Real.log (t / (t-2*d))
def loss (t d : ℝ) := 4*d / ((t-d)*(t-2*d))
def lower (a b : ℝ) := (b-a)/(b+a) + (b-a)/(2*b)

theorem slack_bound {t d : ℝ} (hd : 0 < d) (ht : 2*d < t) :
    slack t d ≤ loss t d := by
  have h1 : 0 < t-2*d := by linarith
  have h2 : 0 < t-d := by linarith
  have h3 : 0 < t := by linarith
  unfold slack loss
  refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (show 0 < t/(t-2*d) by positivity)) (show (0:ℝ) ≤ 2/(t-d) by positivity)).trans ?_
  apply le_of_eq
  field_simp
  ring

theorem loss_bound {a t d : ℝ} (hd : 0 < d) (ha : 2*d < a) (ht : a ≤ t) :
    slack t d ≤ loss a d := by
  apply (slack_bound hd (ha.trans_le ht)).trans
  unfold loss
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos (by linarith) (by linarith))
    (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith))

theorem hi {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (b/a) ≤ (b-a)/a := by
  refine (Real.log_le_sub_one_of_pos (div_pos hb ha)).trans ?_
  rw [sub_div,div_self ha.ne']

theorem lo {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b-a)/b ≤ Real.log (b/a) := by
  have h := hi hb ha
  rw [Real.log_div ha.ne' hb.ne'] at h
  rw [Real.log_div hb.ne' ha.ne', ← neg_sub a b,neg_div]
  linarith

theorem log_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    lower a b ≤ Real.log (b/a) := by
  have hm : 0 < (a+b)/2 := by positivity
  have h := add_le_add (lo ha hm) (lo hm hb)
  rw [Real.log_div hm.ne' ha.ne',Real.log_div hb.ne' hm.ne'] at h
  rw [Real.log_div hb.ne' ha.ne']
  have e : lower a b = ((a+b)/2-a)/((a+b)/2) + (b-(a+b)/2)/b := by
    unfold lower
    rw [add_comm b a]
    field_simp
    ring
  rw [e]
  linarith only [h]

theorem gain_bound {u t d T : ℝ} (hu : 0 < u) (hv : u < t-d) (ht : t ≤ T) :
    8/(T-d)^2 ≤ 2/(u*(t-d-u)) := by
  have hv' : 0 < t-d-u := by linarith
  have hp : 0 < T-d := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (t-d-2*u),mul_nonneg (show 0 ≤ T-t by linarith)
    (show 0 ≤ T+t-2*d by linarith)]

def required (a b c e l h S T : ℝ) :=
  lower a b * lower c e * (8*(h-l)/(T-0.002)^2 - loss S 0.002)
def available (l h R : ℝ) := (h-l)/l * loss R 0.002

def AB := required 0.100 0.133 0.150 0.1655 0.2195 0.236 0.3704 0.419
def AC := required 0.100 0.133 0.170 0.194 0.200 0.208 0.3419 0.399
def BB := required 0.150 0.1655 0.150 0.1655 0.2195 0.225 0.3379 0.369

theorem ab : 0 < AB ∧ available 0.2195 0.236 0.4329 < 0.183 * AB := by
  norm_num [available,AB,required,loss,lower]

theorem ac : 0 < AC ∧ available 0.200 0.208 0.4609 < 0.134 * AC := by
  norm_num [available,AC,required,loss,lower]

theorem bb : 0 < BB ∧ available 0.2195 0.225 0.4439 < 0.439 * BB := by
  norm_num [available,BB,required,loss,lower]

theorem combined {a a' c b r : ℝ}
    (h₁ : a*AB ≤ available 0.2195 0.236 0.4329 + 0.01*AB)
    (h₂ : a'*AB ≤ available 0.2195 0.236 0.4329 + 0.01*AB)
    (h₃ : c*AC ≤ available 0.200 0.208 0.4609 + 0.01*AC)
    (h₄ : b*BB ≤ available 0.2195 0.225 0.4439 + 0.01*BB)
    (h₅ : r ≤ 0.01) :
    a + a' + b + c + r < 1 := by
  have ha : a < 0.193 := lt_of_mul_lt_mul_right (by linarith only [h₁,ab.2]) ab.1.le
  have ha' : a' < 0.193 := lt_of_mul_lt_mul_right (by linarith only [h₂,ab.2]) ab.1.le
  have hc : c < 0.144 := lt_of_mul_lt_mul_right (by linarith only [h₃,ac.2]) ac.1.le
  have hb : b < 0.449 := lt_of_mul_lt_mul_right (by linarith only [h₄,bb.2]) bb.1.le
  linarith only [ha,ha',hc,hb,h₅]
end
end Xinghan.Bridge
