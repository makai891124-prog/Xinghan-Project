import FifteenPulse

/-!
在三价星上展开三角，再把面向指定旧边的一侧与这条边做一次拼接。
外侧端口依次为 C,D,E,X,X。五边形内部唯一的障碍是 X 与 D 同色。
不同插入位置一般产生不同目标图。这里不把其中任意一个成功偷换为指定位置成功。
-/

namespace Xinghan.Marked
open Q

/-- Starting just before the port C, the five successive inner edges must avoid zero. -/
def pentagonOpen (c d e x : P) (y : Q) :=
  y ≠ 0 ∧ y + exp c ≠ 0 ∧ y + exp c + exp d ≠ 0 ∧
  y + exp c + exp d + exp e ≠ 0 ∧ y + exp c + exp d + exp e + exp x ≠ 0

theorem pentagon_unique {c d e : P} (h : distinct c d e) (x : P) (y : Q) :
    pentagonOpen c d e x y ↔ y = exp d ∧ x ≠ d := by
  have t := (sum_zero_iff c d e).mpr h
  have u := (add_eq_dark _ _).mp t
  rw [pentagonOpen,assocQ y,u,assocQ y (exp e),doubleQ,add0]
  simp only [Ne,add_eq_dark]
  constructor
  · rintro ⟨a,b,k,_,f⟩
    cases y with
    | dark => exact False.elim (a rfl)
    | exp i =>
      have eq : i = d := by
        have ne₁ : i ≠ c := fun w => b (congrArg exp w)
        have ne₂ : i ≠ e := fun w => k (congrArg exp w)
        cases i <;> cases c <;> cases d <;> cases e <;> simp_all [distinct]
      subst i
      exact ⟨rfl,fun w => f (congrArg exp w.symm)⟩
  · rintro ⟨rfl,ne⟩
    exact ⟨exp_nz _,fun w => h.1 (Q.exp.inj w).symm,fun w => h.2.1 (Q.exp.inj w),
      exp_nz _,fun w => ne (Q.exp.inj w).symm⟩

theorem pentagon_close {c d e : P} (h : distinct c d e) (x : P) :
    (∃ y, pentagonOpen c d e x y) ↔ exp x + (exp c + exp e) ≠ 0 := by
  have t := (sum_zero_iff c d e).mpr h
  rw [assocQ,plusQ (exp d),← assocQ] at t
  rw [(add_eq_dark _ _).mp t]
  simp only [pentagon_unique h,Ne,add_eq_dark,Q.exp.injEq,exists_eq_left]

variable {S : Type} [DecidableEq S]

def plant (s : List S) (ls : List (List S)) (d : S → Nat) (a b c : List S) :=
  LiveFilm s ((a++b++c)::ls) d

theorem plant_iff {s : List S} {ls : List (List S)} {d : S → Nat} {i : S}
    (m : i ∈ s) (h : LiveFilm s ls (raiseAt i d))
    {a b c : List S} (x : ∀ j ∈ a, j ∈ s) (y : ∀ j ∈ b, j ∈ s) (z : ∀ j ∈ c, j ∈ s) :
    plant s ls d a b c ↔ pulse s ls d a + pulse s ls d b + pulse s ls d c ≠ 0 := by
  have w : ∀ j ∈ a++b, j ∈ s := fun j k => (List.mem_append.mp k).elim (x j) (y j)
  rw [plant,zip_criterion m h w z,pulse_add,Ne,Ne,add_eq_dark]

theorem five_identity (a b c d e : Q) :
    (c+d+e)+(e+a+b)+(b+c+d) = a := by
  rw [assocQ e,← assocQ (c+d+e),assocQ (c+d) e,doubleQ,add0,
      assocQ b c d,assocQ (c+d),assocQ a,← assocQ b,doubleQ,zero_add,
      ← assocQ (c+d),plusQ (c+d) a,assocQ,doubleQ,add0]

theorem three_sites {s : List S} {ls : List (List S)} {u : S → Nat} {i : S}
    (m : i ∈ s) (h : LiveFilm s ls (raiseAt i u))
    {a b c d e : List S} (x : ∀ j ∈ a, j ∈ s) (y : ∀ j ∈ b, j ∈ s)
    (z : ∀ j ∈ c, j ∈ s) (w : ∀ j ∈ d, j ∈ s) (v : ∀ j ∈ e, j ∈ s)
    (light : pulse s ls u a = 1) :
    plant s ls u c d e ∨ plant s ls u e a b ∨ plant s ls u b c d := by
  rw [plant_iff m h z w v,plant_iff m h v x y,plant_iff m h y z w]
  have t := five_identity (pulse s ls u a) (pulse s ls u b) (pulse s ls u c)
    (pulse s ls u d) (pulse s ls u e)
  by_cases g : pulse s ls u c + pulse s ls u d + pulse s ls u e = 0
  · by_cases q : pulse s ls u e + pulse s ls u a + pulse s ls u b = 0
    · right; right
      rw [g,q,zero_add,zero_add,light] at t
      exact fun p => one_nz (t.symm.trans p)
    exact Or.inr (Or.inl q)
  exact Or.inl g

theorem dark_period (p : Nat → Q) (h : ∀ n, p n + p (n+1) + p (n+2) = 0) (n : Nat) :
    p (n+3) = p n := by
  have t := h n
  rw [assocQ] at t
  exact ((add_eq_dark _ _).mp (h (n+1))).symm.trans ((add_eq_dark _ _).mp t).symm

theorem dark_zero (p : Nat → Q) (h : ∀ n, p n + p (n+1) + p (n+2) = 0)
    (k : Nat) (u : k % 3 ≠ 0) (cycle : ∀ n, p (n+k) = p n) : ∀ n, p n = 0 := by
  have many (m i : Nat) : p (i+3*m) = p i := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show i+3*(m+1)=i+3*m+3 by omega,dark_period p h,ih]
  have near (i : Nat) : p (i+1) = p i := by
    by_cases e : k%3 = 1
    · rw [← many (k/3),show i+1+3*(k/3) = i+k by omega,cycle]
    rw [← many (2*k/3),show i+1+3*(2*k/3) = i+k+k by omega,cycle,cycle]
  intro i
  have t := h i
  rw [near (i+1),near,doubleQ,zero_add] at t
  exact t

theorem cyclic_site {s : List S} {ls : List (List S)} {u : S → Nat} {i : S}
    (m : i ∈ s) (h : LiveFilm s ls (raiseAt i u))
    (f : Nat → List S) (valid : ∀ n, ∀ j ∈ f n, j ∈ s)
    (k : Nat) (r : k % 3 ≠ 0) (cycle : ∀ n, f (n+k) = f n)
    (start : Nat) (p : pulse s ls u (f start) ≠ 0) :
    ∃ n, plant s ls u (f n) (f (n+1)) (f (n+2)) := by
  apply Classical.byContradiction
  intro no
  have dark (n : Nat) :
      pulse s ls u (f n) + pulse s ls u (f (n+1)) + pulse s ls u (f (n+2)) = 0 := by
    apply Classical.byContradiction
    intro g
    exact no ⟨n,(plant_iff m h (valid n) (valid (n+1)) (valid (n+2))).mpr g⟩
  exact p (dark_zero (fun n => pulse s ls u (f n)) dark k r
    (fun n => by rw [cycle]) start)

def darkWord (n : Nat) : Q := if n % 3 = 0 then 0 else 1

theorem darkWord_obstruction (n : Nat) :
    darkWord (n+3) = darkWord n ∧ darkWord 1 = 1 ∧
    darkWord n + darkWord (n+1) + darkWord (n+2) = 0 := by
  refine ⟨by unfold darkWord; rw [Nat.add_mod_right],rfl,?_⟩
  unfold darkWord
  split <;> split <;> split <;> first | rfl | omega

end Xinghan.Marked
