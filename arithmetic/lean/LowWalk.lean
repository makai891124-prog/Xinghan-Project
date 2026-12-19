import CrossPair
namespace Xinghan.CrossPair
set_option maxHeartbeats 2000000

def tri (x y z ab ac bc : ℝ) := 1+ab+ac+bc-x-y-z
def step (x ab : ℝ) := 2*x-ab

theorem abc (a b c ab ac bc : ℝ) :
    three a b c ab ac bc = tri (1+a) (1+b) (1+c)
      (two a b ab) (two a c ac) (two b c bc) := by
  unfold three two tri
  ring

theorem walk (a b ab : ℝ) :
    transfer a b ab = step (1+a) (two a b ab) := by
  unfold transfer step two
  ring

theorem chain (a b c d e f ab ac bc bd cd ce de df ef fg : ℝ) :
    6*tri a b c ab ac bc + 4*tri b c d bc bd cd + 2*tri c d e cd ce de
      + 2*tri d e f de df ef
      - 3*ab-6*ac-5*bc-4*bd-2*ce-2*df+fg
      + 3*step a ab + 5*step b bc + 6*step c cd + 4*step d de + 2*step e ef +
      step f fg = 14 := by
  unfold tri step
  ring

theorem chain_lower (u v w z ab ac bc bd ce df fg i j k l m n : ℝ)
    (h : 6*u+4*v+2*w+2*z-3*ab-6*ac-5*bc-4*bd-2*ce-2*df+fg
       +3*i+5*j+6*k+4*l+2*m+n=14) :
    2 ≤ 9*u^2 + 4*v^2 + 2*w^2 + 2*z^2 + 3*ab^2 + 6*ac^2 + 5*bc^2 + 4*bd^2
      + 2*ce^2 + 2*df^2 + fg^2 + (3*i^2+5*j^2+6*k^2+4*l^2+2*m^2+n^2)/3 := by
  linarith [sq_nonneg (u-2/21),sq_nonneg (v-1/7),sq_nonneg (w-1/7),sq_nonneg (z-1/7),
    sq_nonneg (ab+1/7),sq_nonneg (ac+1/7),sq_nonneg (bc+1/7),sq_nonneg (bd+1/7),
    sq_nonneg (ce+1/7),sq_nonneg (df+1/7),sq_nonneg (fg-1/7),
    sq_nonneg (i-3/7),sq_nonneg (j-3/7),sq_nonneg (k-3/7),sq_nonneg (l-3/7),
    sq_nonneg (m-3/7),sq_nonneg (n-3/7)]

theorem chain_trial :
    tri (7/50) (7/50) (8/50) (-7/50) (-7/50) (-7/50) = 7/50 ∧
    tri (7/50) (8/50) (9/50) (-7/50) (-7/50) (-5/50) = 7/50 ∧
    tri (8/50) (9/50) (11/50) (-5/50) (-7/50) (-3/50) = 7/50 ∧
    tri (9/50) (11/50) (14/50) (-3/50) (-7/50) (1/50) = 7/50 ∧
    step (7/50) (-7/50) = 21/50 ∧ step (8/50) (-5/50) = 21/50 ∧
    step (9/50) (-3/50) = 21/50 ∧ step (11/50) (1/50) = 21/50 ∧
    step (14/50) (7/50) = 21/50 := by
  norm_num [tri,step]

theorem aux_chain (a b ab h k : ℝ) (ht : transfer a b ab = 21/50) :
    two a h (-43/50-a-h)=7/50 ∧ two a k (-43/50-a-k)=7/50 ∧
      four a b h k ab (-43/50-a-h) (-43/50-a-k) = -7/50 := by
  unfold transfer at ht
  unfold two four
  refine ⟨by ring,by ring,?_⟩
  linarith

theorem chain_min (n : ℕ) (h : 2 ≤ (n:ℝ)*(7/50)^2) : 103 ≤ n := by
  have hh : (5000:ℝ) ≤ n*49 := by linarith
  have H : 5000 ≤ n*49 := by exact_mod_cast hh
  omega

theorem obstruction (e k : ℝ) (he : 0 ≤ e) (hk : 0 ≤ k)
    (hex : 14 ≤ Real.sqrt (98*e*k)) : 2 ≤ e*k := by
  nlinarith [Real.sq_sqrt (show 0 ≤ 98*e*k by positivity)]

end Xinghan.CrossPair
