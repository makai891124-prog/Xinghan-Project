import Grid978
namespace Xinghan.Grid967
open Grid978 (total total_eq)
def penalty (t : ℕ) := 13200*100000*10^18/(t*(t-6600))+1
def ramp (v r n : ℕ) :=
  let m := min n ((v+r-1)/r)
  m*v-r*m*(m-1)/2

def block (x z i : ℕ) :=
  let c := 16000+20*i
  if c+x ≤ 50000 then 0 else
  let v := c+40
  let k := 100000-z
  let l := 100000-x
  let s := k-v
  let t := l-c
  let lo := max (6*24000) (max (3*t) (6*(l-2*c)))
  let hi := min (6*30020) (4*s)
  let f := penalty s
  let a := 8*100000*10^18/(6*(t-3300)^2)
  let g := f/a+1
  if hi < lo+g then 0 else
  let h := 6*(s-c-20)
  let w := 6*(t-3300)
  let start := max 210 (max ((c+20-13320)/20) (max ((c+20-3300)/60+1)
      (max ((lo+g-h+119)/120) (max ((w+g-hi+239)/240) ((w+g-h+359)/360)))))
  let n := (c+39)/40-start
  let span := n*(hi-lo)-ramp (hi-h-120*start) 120 n-ramp (w-lo-240*start) 240 n
  (span*a-n*f)*3200/(v*v)
def fee (z i : ℕ) :=
  let y := 24000+20*i
  20*penalty (100000-z-y-20)/y+1
def margin (x z : ℕ) := total (block x z) 532 - total (fee z) 301

set_option maxRecDepth 30000
set_option maxHeartbeats 100000000
theorem one : margin 32150 32350 = 4272550048202166 := by decide +kernel
theorem two : margin 32350 32600 = 6534824854530196 := by decide +kernel
theorem three : margin 32600 32900 = 9194707005054435 := by decide +kernel
theorem four : margin 32900 33320 = 8359265456545144 := by decide +kernel

def bands : List (ℕ × ℕ) :=
  [(32150,32350),(32350,32600),(32600,32900),(32900,33320)]

theorem compare (x z : ℕ) (h : (x,z) ∈ bands) :
    (∑ i ∈ Finset.range 301, fee z i) + 4270000000000000 <
    ∑ i ∈ Finset.range 532, block x z i := by
  have g : 4270000000000000 < margin x z := by
    simp [bands] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [one]; decide
    · rw [two]; decide
    · rw [three]; decide
    · rw [four]; decide
  unfold margin at g
  simp only [total_eq] at g
  omega

theorem decay {R : ℕ → ℝ} (start : R 0 ≤ 1662)
    (step : ∀ i < 98, R (i+1) ≤ R i - 17) : R 98 < 0 := by
  have k (i) (hi : i ≤ 98) : R i ≤ 1662 - 17*(i:ℝ) := by
    induction i with
    | zero => simpa using start
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith [ih (by omega),step n (by omega)]
  have h := k 98 le_rfl
  norm_num at h
  linarith
end Xinghan.Grid967
