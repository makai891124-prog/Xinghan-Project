import FifteenChart
import FifteenSearch

/-!
把布尔多项式的系数直接放回同一张图。
一位不在单项式中就固定该转向为正，在其中就把两个方向相加。
在标记侧只用三次平移，不需要把着色作为输入。
-/

namespace Xinghan.Marked
open Q

variable {E : Type} {n : Nat}
abbrev Row (E : Type) := (E → P) → Q
abbrev Sites (E : Type) (n : Nat) := Word (Star E) n

def liveAt (fs : List (Star E)) (f : Row E) :=
  ∀ c, Bit (f c) ∧ (f c ≠ 0 → Proper fs c)

def cap (v : Star E) (i : P) (f : Row E) : Row E :=
  fun c => if turn v c = i then f c else 0

theorem test_live (fs : List (Star E)) : liveAt fs (test fs) := by
  intro c
  by_cases h : Proper fs c
  · rw [test_ok _ _ h]; exact ⟨.inr rfl,fun _ => h⟩
  rw [test_bad _ _ h]; simp [Bit]

theorem cap_live {fs : List (Star E)} {f : Row E} (h : liveAt fs f)
    (v : Star E) (i : P) : liveAt fs (cap v i f) := by
  intro c
  unfold cap
  split
  · exact h c
  simp [Bit]

theorem turn_nz (v : Star E) (c : E → P) (h : passes v c) : turn v c ≠ .z := by
  have u := (factor_ok v c h).2
  intro e
  rw [e,turn_neq,ite_eq_left rfl] at u
  exact one_nz u.symm

theorem cap_split {fs : List (Star E)} {f : Row E} (h : liveAt fs f)
    {v : Star E} (hv : v ∈ fs) (i : P) (c : E → P) :
    exp (i*turn v c) * f c = (exp i + exp (-i)) * cap v .a f c + exp (-i) * f c := by
  by_cases z : f c = 0
  · simp [cap,z]
  have t := turn_nz v c ((h c).2 z v hv)
  unfold cap
  cases e : turn v c with
  | z => exact False.elim (t e)
  | a => simp [spread,assocQ]
  | b => simp

def onGraph (fs : List (Star E)) : {n : Nat} → Sites E n → Prop
  | _, .nil => True
  | _, .cons v vs => v ∈ fs ∧ onGraph fs vs

variable [DecidableEq E]

def select (v : Star E) (j : P) (r : Row E) : Row E := fun d =>
  r d + exp (-j) * r (tilt v .a d) + exp j * r (tilt v .b d)

def mono : {n : Nat} → Sites E n → Row E → ANF n
  | _, .nil, r, .nil => decide (r bare = 1)
  | _, .cons v vs, r, .cons b x => mono vs (if b then r else select v .a r) x

def ink : {n : Nat} → Sites E n → Spec n → E → P
  | _, .nil, .nil => bare
  | _, .cons v vs, .cons i d => tilt v i (ink vs d)

theorem choose_phase (i j : P) (x : Q) :
    (if i = j then x else 0) = x + exp (-j)*(exp i*x) + exp j*(exp (-i)*x) := by
  cases i <;> cases j <;> rcases x with _|(_|_|_) <;> rfl

theorem select_read (s : List E) (hs : s.Nodup) (v : Star E) (hv : onStar s v)
    (j : P) (f : Row E) : select v j (read s f) = read s (cap v j f) := by
  funext d
  unfold select
  rw [← read_tilt s hs v hv,← read_tilt s hs v hv,← read_scale,← read_scale,← read_add,← read_add]
  congr 1
  funext c
  rw [cap,choose_phase,atimes,btimes]

theorem read_bit_base (s : List E) (f : Row E) (t : ∀ c, Bit (f c)) :
    Bit (read s f bare) := by
  induction s generalizing f with
  | nil => exact t _
  | cons x s ih =>
    rw [read,show bare x = .z from rfl,step_zero]
    exact bit_add (bit_add (ih _ fun c => t _) (ih _ fun c => t _)) (ih _ fun c => t _)

theorem bit_decoded (x : Q) (b : Bit x) : asQ (decide (x = 1)) = x := by
  rcases b with h|h <;> rw [h] <;> rfl

theorem mono_sub (v : Star E) (vs : Sites E n) (r : Row E) (b : Bool) :
    sub (mono (.cons v vs) r) b = mono vs (if b then r else select v .a r) := by
  funext x
  rfl

theorem mono_amp (s : List E) (hs : s.Nodup) {fs : List (Star E)} (hc : Covers s fs)
    (vs : Sites E n) (o : onGraph fs vs) {f : Row E} (h : liveAt fs f) (d : Spec n) :
    amplitude (mono vs (read s f)) d = read s f (ink vs d) := by
  induction vs generalizing f with
  | nil =>
    cases d
    rw [amp0,mono,ink]
    exact bit_decoded _ (read_bit_base _ _ (fun c => (h c).1))
  | cons v vs ih =>
    cases d with
    | cons i d =>
      obtain ⟨m,t⟩ := o
      rw [amp_step,mono_sub,mono_sub]
      simp only [Bool.false_eq_true,↓reduceIte,select_read s hs v (hc v m)]
      rw [ih t (cap_live h _ _),ih t h,← read_scale,← read_scale,← read_add,ink,
          ← read_tilt s hs _ (hc v m)]
      exact congrArg (fun g => read s g (ink vs d)) (funext (cap_split h m i)).symm

theorem neg_read (s : List E) (f : Row E) (d : E → P) :
    read s (fun c => f (fun e => -c e)) d = read s f (fun e => -d e) := by
  have t (x : E) (i : P) (c : E → P) :
      (fun e => -put x i c e) = put x (-i) (fun e => -c e) := by
    funext e
    by_cases h : e = x
    · subst e; rw [put_at,put_at]
    rw [put_off h,put_off h]
  induction s generalizing f with
  | nil => rfl
  | cons x s ih =>
    rw [read,read]
    simp only [t,show -P.z = .z from rfl,show -P.a = .b from rfl,show -P.b = .a from rfl]
    rw [ih (fun c => f (put x .z c)),ih (fun c => f (put x .b c)),ih (fun c => f (put x .a c))]
    rw [step,step,nn,assocQ,assocQ,plusQ (_ * _)]

omit [DecidableEq E] in
theorem test_neg (fs : List (Star E)) (c : E → P) :
    test fs (fun e => -c e) = test fs c := by
  apply test_same
  have t (i j : P) : -i ≠ -j ↔ i ≠ j := by cases i <;> cases j <;> decide
  simp only [Proper,passes,sum_zero_iff,distinct,t]

theorem mirror_anchor (s : List E) (fs : List (Star E)) (v : Star E) (d : E → P) :
    read s (cap v .b (test fs)) d =
    read s (cap v .a (test fs)) d * read s (cap v .a (test fs)) d := by
  let f := cap v .a (test fs)
  have eq : cap v .b (test fs) = fun c => f (fun e => -c e) := by
    funext c
    have t : turn v (fun e => -c e) = -turn v c := by simp [turn,invp]
    change cap v .b (test fs) c = cap v .a (test fs) _
    rw [cap,cap,test_neg,t]
    cases turn v c <;> rfl
  have q : (fun c => f c * f c) = f := funext fun c =>
    bit_square ((cap_live (test_live fs) v .a c).1)
  rw [eq,neg_read,read_square]
  change read s f _ = read s (fun c => f c * f c) _
  rw [q]

def chart (s : List E) (fs : List (Star E)) (v : Star E) (vs : Sites E n) :=
  mono vs (select v .a (parity s fs))

theorem chart_read (s : List E) (hs : s.Nodup) {fs : List (Star E)} (hc : Covers s fs)
    (v : Star E) (hv : v ∈ fs) (vs : Sites E n) (o : onGraph fs vs) (i : P) (d : Spec n) :
    Z s fs (tilt v i (ink vs d)) = orbit (chart s fs v vs) i d := by
  have t : parity s fs = read s (test fs) := parity_eq s hs fs hc
  have eq : (fun c => exp (i * turn v c) * test fs c) =
      fun c => exp i * cap v .a (test fs) c + exp (-i) * cap v .b (test fs) c := by
    funext c
    by_cases p : Proper fs c
    · have u := turn_nz v c (p v hv)
      cases g : turn v c with
      | z => exact False.elim (u g)
      | a => simp [cap,g]
      | b => simp [cap,g]
    simp [cap,test_bad _ _ p]
  rw [Z,← read_tilt s hs _ (hc v hv),eq,read_add,read_scale,read_scale,mirror_anchor]
  rw [orbit,chart,t,select_read s hs v (hc v hv),
    mono_amp s hs hc vs o (cap_live (test_live fs) _ _),traceQ,swapMul (exp i),square_exp]

theorem optimal_probe (s : List E) (hs : s.Nodup) {fs : List (Star E)} (hc : Covers s fs)
    (v : Star E) (hv : v ∈ fs) (vs : Sites E n) (o : onGraph fs vs)
    {x : Cube n} (m : Top (chart s fs v vs) x) :
    Z s fs (tilt v .a (ink vs (complement x))) = 1 ∧
    tick .a + active (complement x) = omitted x + 1 ∧
    ∀ i d, Z s fs (tilt v i (ink vs d)) ≠ 0 → omitted x + 1 ≤ tick i + active d := by
  simp only [chart_read s hs hc v hv vs o]
  exact sharp_chart m

end Xinghan.Marked
