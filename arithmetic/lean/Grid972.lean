import Grid978
namespace Xinghan.Grid972
open Grid978 (total total_eq)
def penalty (t : ℕ) := 11200*100000*10^18 / (t*(t-5600))+1

def chunk (x y i : ℕ) :=
  let c := 11400+10*i
  if c+x ≤ 50000 then 0 else
    let v := c+20
    let u := max 5700 (max (c+10-13820) (((c+10)/30+1)*10))
    let n := (c+10-2*u)/10
    let mass := 2*10^18*100*n*(3*v*v+100*(n*n-1))/(3*v^4)
    let k := 100000-y
    let l := 100000-x
    let lo := max (6*23900) (max (3*(l-c)) (6*(l-2*c)))
    let hi := min (6*30520) (min (4*(k-v)) (6*k-9*v))
    let score := (8*(hi-lo)*100000*10^18)/(6*(l-c-2800)^2) - penalty (k-v)
    mass*score/10^18

def charge (y i : ℕ) :=
  let b := 23900+10*i
  10*penalty (100000-y-b-10)/b+1

def margin (x y : ℕ) := total (chunk x y) 1623 - total (charge y) 662
set_option maxHeartbeats 200000000
set_option maxRecDepth 35000

theorem band0 : margin 32340 32380 = 489348265158800 := by decide +kernel
theorem band1 : margin 32380 32430 = 675083056750887 := by decide +kernel
theorem band2 : margin 32430 32500 = 621146735260639 := by decide +kernel
theorem band3 : margin 32500 32600 = 413527725448386 := by decide +kernel
theorem band4 : margin 32600 32730 = 460018880240471 := by decide +kernel
theorem band5 : margin 32730 32890 = 674825541413550 := by decide +kernel
theorem band6 : margin 32890 33080 = 944025878498467 := by decide +kernel
theorem band7 : margin 33080 33320 = 240688156385061 := by decide +kernel

def bands : List (ℕ × ℕ) :=
  [(32340,32380),(32380,32430),(32430,32500),(32500,32600),(32600,32730),(32730,32890),(32890,33080),(33080,33320)]

theorem compare (x y : ℕ) (h : (x,y) ∈ bands) :
    (∑ j ∈ Finset.range 662, charge y j) + 240688156385061 ≤
    ∑ i ∈ Finset.range 1623, chunk x y i := by
  have g : 240688156385061 ≤ margin x y := by
    simp [bands] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [band0]; decide
    · rw [band1]; decide
    · rw [band2]; decide
    · rw [band3]; decide
    · rw [band4]; decide
    · rw [band5]; decide
    · rw [band6]; decide
    · rw [band7]
  unfold margin at g
  simp only [total_eq] at g
  omega

theorem decay {R : ℕ → ℝ} (start : R 0 ≤ 1410)
    (step : ∀ i < 57, R (i+1) ≤ R i - 25) : R 57 < 0 := by
  have k (i) (hi : i ≤ 57) : R i ≤ 1410 - 25*(i:ℝ) := by
    induction i with
    | zero => simpa using start
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith [ih (by omega),step n (by omega)]
  have h := k 57 le_rfl
  norm_num at h
  linarith
end Xinghan.Grid972
