import FifteenPhase

/-!
一个边名只读一次。递归相当于同时给每条边赋一个非零颜色。
每个坐标上的三点变换可逆，证明不需要给图的大小设上限。
-/

namespace Xinghan.Marked

open Q

variable {E : Type} [DecidableEq E]

def put (x : E) (i : P) (d : E → P) : E → P :=
  fun y => if y = x then i else d y

@[simp]
theorem put_at (x : E) (i : P) (d : E → P) : put x i d x = i := by simp [put]

theorem put_off {x y : E} (h : y ≠ x) (i : P) (d : E → P) :
    put x i d y = d y := by simp [put,h]

def bump (x : E) (k : P) (d : E → P) : E → P := put x (d x + k) d

theorem bump_at (x : E) (k : P) (d : E → P) : bump x k d x = d x + k := put_at ..

theorem bump_off {x y : E} (h : y ≠ x) (k : P) (d : E → P) :
    bump x k d y = d y := put_off h ..

theorem bump_add (x : E) (i j : P) (d : E → P) :
    bump x i (bump x j d) = bump x (j+i) d := by
  funext y
  by_cases h : y = x
  · subst y; rw [bump_at,bump_at,bump_at,assocp]
  rw [bump_off h,bump_off h,bump_off h]

theorem bump_comm (x y : E) (i j : P) (d : E → P) :
    bump x i (bump y j d) = bump y j (bump x i d) := by
  by_cases h : y = x
  · subst y; rw [bump_add,bump_add,addp]
  funext u
  by_cases k : u = x
  · subst u; rw [bump_at,bump_off (Ne.symm h),bump_off (Ne.symm h),bump_at]
  by_cases l : u = y
  · subst u; rw [bump_off k,bump_at,bump_at,bump_off k]
  rw [bump_off k,bump_off l,bump_off l,bump_off k]

@[simp]
theorem bump_zero (x : E) (d : E → P) : bump x .z d = d := by
  funext y
  by_cases h : y = x
  · subst y; rw [bump_at,zp]
  exact bump_off h ..

def bare {E : Type} : E → P := fun _ => .z

def step (i : P) (u v w : Q) : Q := u + exp i * v + exp (-i) * w

theorem step_add (i : P) (u v w x y t : Q) :
    step i (u+x) (v+y) (w+t) = step i u v w + step i x y t := by
  unfold step
  rw [splash,splash,swapAdd u,swapAdd]

theorem step_scale (i : P) (r u v w : Q) :
    step i (r*u) (r*v) (r*w) = r * step i u v w := by
  unfold step
  rw [splash,splash,← massoc,← massoc (exp (-i)),prodQ (exp i) r,prodQ (exp (-i)) r,
      massoc,massoc r (exp (-i))]

theorem step_shift (i k : P) (u v w : Q) :
    step i u (exp k * v) (exp (-k) * w) = step (i+k) u v w := by
  unfold step
  rw [← massoc,← massoc (exp (-i)),← exp_add,← exp_add,← invp]

theorem step_injective_zero (u v w : Q) (h : ∀ i, step i u v w = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have ha := h .a
  have hb := h .b
  have hz : u + v + w = 0 := by
    simpa only [step, show -P.z = .z from rfl, show exp .z = 1 from rfl, one_mul] using h .z
  have eq : v + w = 0 := by
    have t : step .a u v w + step .b u v w = 0 := by rw [ha,hb,add0]
    unfold step at t
    rw [swapAdd,swapAdd u, doubleQ, zero_add, ← spread, ← spread,
      show exp .a + exp .b = 1 from rfl,
      show exp (-P.a) + exp (-P.b) = 1 from rfl, one_mul, one_mul] at t
    exact t
  rw [assocQ,eq,add0] at hz
  have vw := (add_eq_dark v w).mp eq
  unfold step at ha
  rw [hz,zero_add,vw,← spread,show exp .a + exp (-P.a) = 1 from rfl,one_mul] at ha
  exact ⟨hz,vw.trans ha,ha⟩

def read : List E → ((E → P) → Q) → (E → P) → Q
  | [], f, _ => f bare
  | x :: s, f, d => step (d x)
      (read s (fun c => f (put x .z c)) d)
      (read s (fun c => f (put x .a c)) d)
      (read s (fun c => f (put x .b c)) d)

theorem read_congr (s : List E) (f : (E → P) → Q) {d t : E → P}
    (h : ∀ x ∈ s, d x = t x) : read s f d = read s f t := by
  induction s generalizing f with
  | nil => rfl
  | cons x s ih =>
    have k : ∀ y ∈ s, d y = t y := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [read,read,h x (by simp),ih _ k,ih _ k,ih _ k]

theorem read_zero (s : List E) (d : E → P) : read s (fun _ => 0) d = 0 := by
  induction s with
  | nil => rfl
  | cons x s ih => simp only [read,ih,step,mul0,add0]

theorem read_scale (s : List E) (f : (E → P) → Q) (d : E → P) (r : Q) :
    read s (fun c => r * f c) d = r * read s f d := by
  induction s generalizing f with
  | nil => rfl
  | cons x s ih => rw [read,read,ih,ih,ih,step_scale]

theorem read_add (s : List E) (f g : (E → P) → Q) (d : E → P) :
    read s (fun c => f c + g c) d = read s f d + read s g d := by
  induction s generalizing f g with
  | nil => rfl
  | cons x s ih => rw [read,read,read,ih,ih,ih,step_add]

theorem read_shift (s : List E) (hs : s.Nodup) (x : E) (hx : x ∈ s)
    (k : P) (f : (E → P) → Q) (d : E → P) :
    read s (fun c => exp (k * c x) * f c) d = read s f (bump x k d) := by
  induction s generalizing f with
  | nil => simp at hx
  | cons y s ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hs
    rw [read,read]
    rcases List.mem_cons.mp hx with h|h
    · subst y
      have off : ∀ u ∈ s, bump x k d u = d u := by
        intro u hu
        exact bump_off (fun eq : u = x => hn (eq ▸ hu)) ..
      simp only [put_at,timesz,timesa,timesb,show exp .z = 1 from rfl, one_mul,
        read_scale,bump_at,read_congr s _ off,step_shift]
    have hxy : x ≠ y := by intro e; exact hn (e ▸ h)
    simp only [put_off hxy, ih ht h, bump_off (Ne.symm hxy)]

def mask (s : List E) (c : E → P) : E → P :=
  fun x => if x ∈ s then c x else .z

theorem mask_cons (x : E) (s : List E) (c : E → P) :
    mask (x::s) c = put x (c x) (mask s c) := by
  funext y
  by_cases h : y = x
  · subst y; simp [mask,put]
  simp [mask,put,h]

theorem read_separates (s : List E) (hs : s.Nodup) (f : (E → P) → Q)
    (h : ∀ d, read s f d = 0) (c : E → P) : f (mask s c) = 0 := by
  induction s generalizing f with
  | nil => rw [show mask [] c = bare by funext y; simp [mask,bare]]; exact h bare
  | cons x s ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hs
    rw [mask_cons]
    apply ih ht (fun t => f (put x (c x) t))
    intro d
    have k : ∀ i, step i
        (read s (fun t => f (put x .z t)) d)
        (read s (fun t => f (put x .a t)) d)
        (read s (fun t => f (put x .b t)) d) = 0 := by
      intro i
      have off : ∀ y ∈ s, put x i d y = d y := by
        intro y hy
        exact put_off (fun eq : y = x => hn (eq ▸ hy)) ..
      have r := h (put x i d)
      rw [read,put_at, read_congr s _ off,read_congr s _ off,read_congr s _ off] at r
      exact r
    obtain ⟨hz,ha,hb⟩ := step_injective_zero _ _ _ k
    cases c x
    · exact hz
    · exact ha
    · exact hb

end Xinghan.Marked
