import FifteenNet

/-!
固定网的恒等回返。读数等于同一份函数 c 上各时段权重相乘后的一次求和。
这里没有为各个时段另选独立的着色，也不假设任何时间动力学。
-/

namespace Xinghan.Marked

open Q

variable {E : Type}

theorem exp_zero : exp .z = 1 := rfl

theorem weight_bare (s : List E) (c : E → P) : weight s bare c = 1 := by
  induction s with
  | nil => rfl
  | cons x s ih => rw [weight,ih,mul1]; rfl

theorem weight_congr (s : List E) (d : E → P) {c k : E → P}
    (h : ∀ x ∈ s, c x = k x) : weight s d c = weight s d k := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [weight,weight,h x (by simp),ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

def charge : List E → (E → P) → P
  | [], _ => .z
  | x::s, d => d x + charge s d

theorem weight_rot (s : List E) (d c : E → P) :
    weight s d (fun x => .a + c x) = exp (charge s d) * weight s d c := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [weight,charge,weight,distpr,timesa,exp_add,ih,exp_add,swapMul]

theorem proper_rot (fs : List (Star E)) (c : E → P) :
    Proper fs (fun x => P.a + c x) ↔ Proper fs c := by
  have inj : ∀ i j : P, P.a+i ≠ P.a+j ↔ i ≠ j := by
    intro i j; cases i <;> cases j <;> decide
  simp only [Proper,passes,sum_zero_iff,distinct,inj]

theorem proper_agrees {s : List E} {fs : List (Star E)} (hc : Covers s fs)
    {c k : E → P} (h : ∀ x ∈ s, c x = k x) (t : Proper fs c) : Proper fs k := by
  intro v hv
  obtain ⟨hx,hy,hu⟩ := hc v hv
  unfold passes
  rw [← h _ hx,← h _ hy,← h _ hu]
  exact t v hv

theorem test_same {fs : List (Star E)} {c k : E → P} (h : Proper fs c ↔ Proper fs k) :
    test fs c = test fs k := by
  by_cases t : Proper fs c
  · rw [test_ok _ _ t,test_ok _ _ (h.mp t)]
  rw [test_bad _ _ t,test_bad _ _ (fun r => t (h.mpr r))]

variable [DecidableEq E]

theorem weight_put (s : List E) {x : E} (hx : x ∉ s) (i : P) (d c : E → P) :
    weight s d (put x i c) = weight s d c := by
  apply weight_congr
  intro y hy
  exact put_off (fun e : y = x => hx (e ▸ hy)) ..

theorem step_zero (u v w : Q) : step .z u v w = u+v+w := by
  unfold step
  rw [show -P.z = .z from rfl, exp_zero, one_mul,one_mul]

theorem read_weight (s : List E) (hs : s.Nodup) (f : (E → P) → Q) (d : E → P) :
    read s (fun c => weight s d c * f c) bare = read s f d := by
  induction s generalizing f with
  | nil => simp [read,weight]
  | cons x s ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hs
    rw [read,read,show bare x = .z from rfl,step_zero]
    simp only [weight,put_at,timesz,timesa,timesb,weight_put s hn,exp_zero,
      one_mul,massoc,read_scale,ih ht,step]

theorem Z_join (s : List E) (hs : s.Nodup) (fs : List (Star E)) (d t : E → P) :
    Z s fs (fun x => d x + t x) =
      read s (fun c => (weight s d c * weight s t c) * test fs c) bare := by
  simp only [← weight_join,read_weight s hs,Z]

theorem read_cycle (s : List E) (hs : s.Nodup) (f g : (E → P) → Q)
    (h : ∀ c k, (∀ x ∈ s, P.a + c x = k x) → f c = g k) :
    read s f bare = read s g bare := by
  induction s generalizing f g with
  | nil => exact h bare bare (by simp)
  | cons x s ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hs
    have rot (i : P) : read s (fun c => f (put x i c)) bare =
        read s (fun c => g (put x (.a+i) c)) bare := by
      apply ih ht
      intro c k t
      apply h
      intro y hy
      rcases List.mem_cons.mp hy with e|m
      · subst y; rw [put_at,put_at]
      have hn' : y ≠ x := fun e => hn (e ▸ m)
      rw [put_off hn',put_off hn',t y m]
    rw [read,read,show bare x = .z from rfl,step_zero,step_zero,rot,rot,rot,plusQ (_ + _),← assocQ]
    rfl

theorem charge_law (s : List E) (hs : s.Nodup) (fs : List (Star E)) (hc : Covers s fs)
    (d : E → P) (hn : Z s fs d ≠ 0) : charge s d = .z := by
  have eq : exp (charge s d) * Z s fs d = Z s fs d := by
    unfold Z
    rw [← read_weight s hs (test fs) d,← read_scale]
    apply read_cycle s hs
    intro c k t
    have ht : Proper fs c ↔ Proper fs k :=
      (proper_rot fs c).symm.trans ⟨proper_agrees hc t,
        proper_agrees hc (fun x hx => (t x hx).symm)⟩
    rw [← weight_congr s d t,weight_rot,massoc,test_same ht]
  obtain ⟨r,hr⟩ := unitQ _ hn
  have one := congrArg (fun v => v*r) eq
  change exp (charge s d) * Z s fs d * r = Z s fs d * r at one
  rw [massoc,hr,mul1] at one
  exact Q.exp.inj one

end Xinghan.Marked
