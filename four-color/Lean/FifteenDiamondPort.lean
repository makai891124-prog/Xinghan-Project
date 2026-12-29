import FifteenDiamondDirection

/-!
保留两个端口的任意取值，在真实的四个三端口上求和。
内部恰有两份记录。端口不合或有向和为零时读数为零。
-/
namespace Xinghan.Marked.Diamond

open Q Side

variable {i j k n r : Nat} {b c d : Edge → P} {t x y : P}

theorem unique (a₀ : Fits i x t c) (b₀ : Fits i x y c) : t=y := by
  have h : x+t = x+y :=
    ((fit_values i x t c).mp a₀).1.symm.trans ((fit_values i x y c).mp b₀).1
  have k := congrArg (fun q => -x + q) h
  simpa only [← assocp,np,pz] using k

theorem fit_mix (i : Nat) (x t : P) (b c : Edge → P) :
    Fits i x t (mix (inside i) b c) ↔ Fits i x t b := by
  unfold Fits
  constructor <;> intro h e m <;> simpa only [mix,ite_eq_left m] using h e m

theorem zero_fit (a : ¬Fits i x t b) : spike (inside i) (paint x t) b = 0 :=
  Classical.byContradiction fun h => a (spike_case _ _ _ h)

theorem split (i j : Nat) (b c : Edge → P) :
    test (tile i j) (mix (inside i) b c) =
    if c (j,port) = c (i,port) then
      spike (inside i) (paint (c (i,port)) .a) b +
      spike (inside i) (paint (c (i,port)) .b) b else 0 := by
  have r := proper_tile i j (mix (inside i) b c)
  have left : mix (inside i) b c (i,port) = c (i,port) := by simp [mix,outside]
  have right : mix (inside i) b c (j,port) = c (j,port) := by simp [mix,outside]
  rw [left,right,fit_mix,fit_mix] at r
  split
  next h =>
    by_cases m : Fits i (c (i,port)) .a b
    · have l : ¬Fits i (c (i,port)) .b b := fun v =>
        (by decide : P.a ≠ P.b) (unique m v)
      rw [test_ok _ _ (r.mpr ⟨h,.inl m⟩),spike_hit m,zero_fit l,add0]
    rw [zero_fit m,zero_add]
    by_cases n : Fits i (c (i,port)) .b b
    · rw [test_ok _ _ (r.mpr ⟨h,.inr n⟩),spike_hit n]
    rw [test_bad _ _ (fun v => (r.mp v).2.elim m n),zero_fit n]
  next h => exact test_bad _ _ (fun v => h (r.mp v).1)

def out (i j : Nat) (d : Edge → P) (c : Edge → P) : Q :=
  if c (j,port) = c (i,port) then
    if turnSum i d = .z then 0 else exp (charge (inside i) d * c (i,port))
  else 0

theorem port_value (i j : Nat) (d c : Edge → P) :
    part (inside i) (test (tile i j)) d c = out i j d c := by
  unfold part out
  by_cases eq : c (j,port) = c (i,port)
  · simp only [split,ite_eq_left eq,read_add,hit_weight (inside_nodup _),pair_value]
  simp only [split,ite_eq_right eq,read_zero]

end Xinghan.Marked.Diamond
