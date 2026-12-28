import FifteenControl

/-!
固定一个非零转向为 +1 后，剩余 n 个转向各有两个选择。
这里在任意布尔多项式上证明精确的频率下界与构造，不假设多项式非零。
X = false, true 对应转向 +1, -1。外层求迹把全局反向的另一份读数加回来。
-/

namespace Xinghan.Marked
open Q

inductive Word (α : Type) : Nat → Type
  | nil : Word α 0
  | cons {n : Nat} (a : α) (t : Word α n) : Word α (n+1)

variable {n : Nat}

abbrev Cube (n : Nat) := Word Bool n
abbrev Spec (n : Nat) := Word P n
abbrev ANF (n : Nat) := Cube n → Bool

def asQ (b : Bool) : Q := if b then 1 else 0

def tick (i : P) : Nat := if i = .z then 0 else 1

def active : {n : Nat} → Spec n → Nat
  | _, .nil => 0
  | _, .cons i d => tick i + active d

def omitted : {n : Nat} → Cube n → Nat
  | _, .nil => 0
  | _, .cons b x => (if b then 0 else 1) + omitted x

def complement : {n : Nat} → Cube n → Spec n
  | _, .nil => .nil
  | _, .cons b x => .cons (if b then .z else .a) (complement x)

theorem complement_size (x : Cube n) : active (complement x) = omitted x := by
  induction x with
  | nil => rfl
  | cons b x ih => cases b <;> rw [complement,active,ih] <;> rfl

def sub (f : ANF (n+1)) (b : Bool) : ANF n := fun x => f (.cons b x)

def atBit : {n : Nat} → ANF n → Cube n → Q
  | _, f, .nil => asQ (f .nil)
  | _, f, .cons x t => atBit (sub f false) t + asQ x * atBit (sub f true) t

def sumCube : {n : Nat} → (Cube n → Q) → Q
  | 0, f => f .nil
  | _+1, f => sumCube (fun t => f (.cons false t)) + sumCube (fun t => f (.cons true t))

theorem sumCube_add (f g : Cube n → Q) : sumCube (fun t => f t + g t) = sumCube f + sumCube g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumCube,ih]; rw [swapAdd]

theorem sumCube_scale (a : Q) (f : Cube n → Q) : sumCube (fun t => a * f t) = a * sumCube f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumCube,ih,splash]

def wave : {n : Nat} → Spec n → Cube n → Q
  | _, .nil, .nil => 1
  | _, .cons i d, .cons x t => exp (if x then -i else i) * wave d t

def amplitude (f : ANF n) (d : Spec n) : Q :=
  sumCube (fun x => wave d x * atBit f x)

theorem amp0 (f : ANF 0) : amplitude f .nil = asQ (f .nil) := by
  simp [amplitude,sumCube,wave,atBit]

theorem amp_step (f : ANF (n+1)) (i : P) (d : Spec n) :
    amplitude f (.cons i d) =
      (exp i + exp (-i)) * amplitude (sub f false) d + exp (-i) * amplitude (sub f true) d := by
  unfold amplitude
  rw [sumCube]
  simp only [wave,atBit,Bool.false_eq_true,↓reduceIte,asQ,zero_mul,one_mul,add0]
  simp only [massoc,splash]
  rw [sumCube_add,sumCube_scale,sumCube_scale,sumCube_scale,spread,assocQ]

def DeadBelow (f : ANF n) (k : Nat) := ∀ x, f x = true → k ≤ omitted x

def Top (f : ANF n) (x : Cube n) := f x = true ∧ DeadBelow f (omitted x)

theorem dead_lo {f : ANF (n+1)} {k : Nat} (h : DeadBelow f k) :
    DeadBelow (sub f false) (k-1) := by
  intro x hx
  have w := h (.cons false x) hx
  simp [omitted] at w
  omega

theorem dead_hi {f : ANF (n+1)} {k : Nat} (h : DeadBelow f k) :
    DeadBelow (sub f true) k := by
  intro x hx
  simpa [omitted] using h (.cons true x) hx

theorem pair_amp (i : P) (a b : Q) (k l : Nat)
    (la : l < k-1 → a = 0) (ha : l = k-1 → Bit a)
    (lb : l < k → b = 0) (hb : l = k → Bit b) :
    let w := (exp i + exp (-i)) * a + exp (-i) * b
    (tick i + l < k → w = 0) ∧ (tick i + l = k → Bit w) := by
  by_cases e : i = .z
  · subst i
    simp only [tick,↓reduceIte,Nat.zero_add,doubleQ,zero_mul,zero_add,
      show -P.z = .z from rfl,exp_zero,one_mul]
    exact ⟨lb,hb⟩
  simp only [two i e,one_mul,tick,e,↓reduceIte]
  constructor
  · intro h
    rw [la (by omega),lb (by omega),mul0,add0]
  intro h
  rw [lb (by omega),mul0,add0]
  exact ha (by omega)

theorem amp_bound (f : ANF n) (d : Spec n) (k : Nat) (h : DeadBelow f k) :
    (active d < k → amplitude f d = 0) ∧ (active d = k → Bit (amplitude f d)) := by
  induction d generalizing k with
  | nil =>
    rw [amp0,active]
    cases g : f .nil with
    | false => simp [asQ,Bit]
    | true =>
      have r : k ≤ 0 := h .nil g
      simp [asQ,Bit,show k = 0 by omega]
  | cons i d ih =>
    rw [amp_step,active]
    obtain ⟨a,b⟩ := ih _ _ (dead_lo h)
    obtain ⟨c,e⟩ := ih _ _ (dead_hi h)
    exact pair_amp _ _ _ _ _ a b c e

theorem top_amp {f : ANF n} {x : Cube n} (h : Top f x) :
    amplitude f (complement x) = 1 := by
  induction x with
  | nil => rw [complement,amp0,h.1]; rfl
  | cons b x ih =>
    obtain ⟨p,q⟩ := h
    cases b with
    | true =>
      have l := dead_hi q
      simp only [omitted,↓reduceIte,Nat.zero_add] at l
      have e := ih (f := sub f true) ⟨p,l⟩
      rw [complement,amp_step,e]
      simp only [↓reduceIte,show -P.z = .z from rfl,doubleQ,zero_mul,zero_add,mul1]
      rfl
    | false =>
      have l := dead_lo q
      have t := dead_hi q
      simp [omitted] at l t
      have e := ih (f := sub f false) ⟨p,l⟩
      have r := (amp_bound _ (complement x) _ t).1 (by rw [complement_size]; omega)
      rw [complement,amp_step,r,e]
      rfl

def traceQ (x : Q) := x + x*x

def orbit (f : ANF n) (i : P) (d : Spec n) := traceQ (exp i * amplitude f d)

theorem orbit_bound {f : ANF n} {k : Nat} (h : DeadBelow f k) (i : P) (d : Spec n)
    (live : orbit f i d ≠ 0) : k+1 ≤ tick i + active d := by
  have t := amp_bound f d k h
  by_cases a : active d < k
  · apply False.elim
    apply live
    rw [orbit,t.1 a,mul0,traceQ,mul0,add0]
  by_cases z : i = .z
  · subst i
    by_cases e : active d = k
    · apply False.elim
      apply live
      rw [orbit,exp_zero,one_mul,traceQ,bit_square (t.2 e),doubleQ]
    omega
  simp only [tick,z,↓reduceIte]
  omega

/-- The complement of ANY highest-degree monomial is optimal in turn coordinates.
    One more active coordinate at the anchor is essential to this particular readout. -/
theorem sharp_chart {f : ANF n} {x : Cube n} (h : Top f x) :
    orbit f .a (complement x) = 1 ∧ tick .a + active (complement x) = omitted x + 1 ∧
    ∀ i d, orbit f i d ≠ 0 → omitted x + 1 ≤ tick i + active d := by
  refine ⟨?_,?_,orbit_bound h.2⟩
  · rw [orbit,top_amp h]; rfl
  rw [complement_size,Nat.add_comm]
  rfl

theorem top_exists {f : ANF n} (p : ∃ x, f x = true) : ∃ x, Top f x := by
  have aux (k : Nat) (t : ∃ x, f x = true ∧ omitted x ≤ k) : ∃ x, Top f x := by
    induction k with
    | zero =>
      obtain ⟨x,h,e⟩ := t
      exact ⟨x,h,fun y _ => Nat.le_trans e (Nat.zero_le (omitted y))⟩
    | succ k ih =>
      by_cases lo : ∃ x, f x = true ∧ omitted x ≤ k
      · exact ih lo
      obtain ⟨x,h,e⟩ := t
      refine ⟨x,h,fun y m => ?_⟩
      have u : ¬ omitted y ≤ k := fun l => lo ⟨y,m,l⟩
      omega
  obtain ⟨x,h⟩ := p
  exact aux _ ⟨x,h,Nat.le_refl _⟩

theorem orbit_present (f : ANF n) :
    (∃ i d, orbit f i d ≠ 0) ↔ ∃ x, f x = true := by
  constructor
  · rintro ⟨i,d,h⟩
    apply Classical.byContradiction
    intro no
    have all : DeadBelow f (tick i + active d) :=
      fun x e => False.elim (no ⟨x,e⟩)
    have u := orbit_bound all i d h
    omega
  intro p
  obtain ⟨x,t⟩ := top_exists p
  exact ⟨.a,complement x,by rw [(sharp_chart t).1]; exact one_nz⟩

end Xinghan.Marked
