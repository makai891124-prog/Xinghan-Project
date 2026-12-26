import SwitchSieve

/-!
# 开关立方体上的符号、差分与正交

指标表以外的位固定为假。字符和变换都取整数值，反演与平方和公式
保留因子 2 的幂。证明按任意指标表归纳，无须展开指定图的着色表。
-/

namespace Xinghan.SignCube

open Xinghan.Fixed (raiseBit switchCube cube_off cube_nodup)
open Classical

variable {I X Y : Type}

def sigma (a b : Bool) : Int := if a && b then -1 else 1

def character (L : List I) (t x : I → Bool) : Int :=
  (L.map (fun i => sigma (t i) (x i))).prod

noncomputable def total (L : List I) (f : (I → Bool) → Int) : Int :=
  ((switchCube L).map f).sum

noncomputable def walsh (L : List I) (f : (I → Bool) → Int) (t : I → Bool) : Int :=
  total L (fun x => f x * character L t x)

noncomputable def indicator (P : (I → Bool) → Prop) (x : I → Bool) : Int :=
  if P x then 1 else 0

theorem sum_scale (xs : List X) (f : X → Int) (a : Int) :
    (xs.map (fun x => a * f x)).sum = a * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Int.mul_add]

theorem sum_add (xs : List X) (f g : X → Int) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem sum_zero {xs : List X} {f : X → Int} (h : ∀ x ∈ xs, f x = 0) :
    (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,h x List.mem_cons_self,
      ih (fun y m => h y (List.mem_cons_of_mem _ m)),Int.zero_add]

theorem sum_swap (xs : List X) (ys : List Y) (f : X → Y → Int) :
    (xs.map (fun x => (ys.map (fun y => f x y)).sum)).sum =
      (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum := by
  induction xs with
  | nil => exact (sum_zero (xs := ys) (f := fun _ => 0) (fun _ _ => rfl)).symm
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact (sum_add ys (f x) (fun y => (xs.map (fun u => f u y)).sum)).symm

theorem total_congr {L : List I} {f g : (I → Bool) → Int}
    (h : ∀ x ∈ switchCube L, f x = g x) : total L f = total L g :=
  congrArg List.sum (List.map_congr_left h)

theorem total_cons (i : I) (L : List I) (f : (I → Bool) → Int) :
    total (i :: L) f = total L f + total L (fun x => f (raiseBit i x)) := by
  simp only [total,switchCube,List.map_append,List.sum_append,List.map_map,Function.comp_def]

theorem prod_mul (xs : List X) (f g : X → Int) :
    (xs.map f).prod * (xs.map g).prod = (xs.map (fun x => f x * g x)).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.prod_cons,← ih]
    ac_rfl

theorem prod_raise (i : I) (L : List I) (fresh : i ∉ L)
    (f : I → Bool → Int) (x : I → Bool) :
    (L.map (fun j => f j (raiseBit i x j))).prod = (L.map (fun j => f j (x j))).prod := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro j hj
  have ne : j ≠ i := fun eq => fresh (eq ▸ hj)
  simp [raiseBit,ne]

/-- 任意局部整数因子的乘积求和，可逐位相加再相乘。 -/
theorem product_sum (L : List I) (nd : L.Nodup) (f : I → Bool → Int) :
    total L (fun x => (L.map (fun i => f i (x i))).prod) =
      (L.map (fun i => f i false + f i true)).prod := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    let g := fun x : I → Bool => (L.map (fun j => f j (x j))).prod
    have off (x) (m : x ∈ switchCube L) :
        ((i :: L).map (fun j => f j (x j))).prod = f i false * g x := by
      simp [cube_off m fresh,g]
    have on (x) (_ : x ∈ switchCube L) :
        ((i :: L).map (fun j => f j (raiseBit i x j))).prod = f i true * g x := by
      rw [List.map_cons,List.prod_cons,prod_raise i L fresh f x]
      simp [raiseBit,g]
    have scale (a : Int) : total L (fun x => a * g x) = a * total L g :=
      sum_scale _ g a
    have tail : total L g = _ := ih unique
    rw [total_cons,total_congr off,total_congr on,scale,scale,tail,← Int.add_mul,
      List.map_cons,List.prod_cons]

theorem walsh_product (L : List I) (nd : L.Nodup) (f : I → Bool → Int) (t : I → Bool) :
    walsh L (fun x => (L.map (fun i => f i (x i))).prod) t =
      (L.map (fun i => f i false * sigma (t i) false + f i true * sigma (t i) true)).prod := by
  unfold walsh character
  simp only [prod_mul]
  exact product_sum L nd (fun i b => f i b * sigma (t i) b)

theorem character_swap (L : List I) (t x : I → Bool) :
    character L t x = character L x t := by
  simp [character,sigma,Bool.and_comm]

theorem sigma_pair (a b : Bool) :
    sigma a false * sigma b false + sigma a true * sigma b true = if a = b then 2 else 0 := by
  cases a <;> cases b <;> rfl

theorem orthogonal (L : List I) (nd : L.Nodup) (r t : I → Bool) :
    total L (fun x => character L r x * character L t x) =
      if ∀ i ∈ L, r i = t i then (2 : Int) ^ L.length else 0 := by
  change walsh L (fun x => (L.map (fun i => sigma (r i) (x i))).prod) t = _
  rw [walsh_product L nd (fun i => sigma (r i)) t]
  simp only [sigma_pair]
  clear nd
  induction L with
  | nil => simp
  | cons i L ih =>
    by_cases a : r i = t i
    · simp [ih,a,Int.pow_succ']
      split <;> simp
    · simp [a]

/-- 第一位选中时做差，否则求和。所有位均选中给出全阶交错差分。 -/
theorem walsh_cons (i : I) (L : List I) (fresh : i ∉ L)
    (f : (I → Bool) → Int) (t : I → Bool) :
    walsh (i :: L) f t =
      walsh L (fun x => f x + sigma (t i) true * f (raiseBit i x)) t := by
  unfold walsh
  rw [total_cons]
  unfold total
  rw [← sum_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x m
  unfold character
  simp only [List.map_cons,List.prod_cons,prod_raise i L fresh (fun j => sigma (t j)) x,
    cube_off m fresh,show raiseBit i x i = true by simp [raiseBit],
    show sigma (t i) false = 1 by simp [sigma],Int.one_mul,Int.add_mul]
  ac_rfl

theorem adjoint (L : List I) (f g : (I → Bool) → Int) :
    total L (fun x => walsh L f x * g x) = total L (fun y => f y * walsh L g y) := by
  let kernel := fun x y => g x * (f y * character L x y)
  calc
    _ = total L (fun x => total L (kernel x)) := by
      apply total_congr
      intro x _
      rw [Int.mul_comm]
      exact (sum_scale _ (fun y => f y * character L x y) (g x)).symm
    _ = total L (fun y => total L (fun x => kernel x y)) := sum_swap _ _ kernel
    _ = _ := by
      apply total_congr
      intro y _
      change total L (fun x => kernel x y) = f y * total L (fun x => g x * character L y x)
      have scale := sum_scale (switchCube L) (fun x => g x * character L y x) (f y)
      refine Eq.trans ?_ scale
      apply total_congr
      intro x _
      unfold kernel
      rw [character_swap L x y]
      ac_rfl

theorem sum_single {xs : List X} (nd : xs.Nodup) {x : X} (hx : x ∈ xs)
    {f : X → Int} (h : ∀ y ∈ xs, y ≠ x → f y = 0) : (xs.map f).sum = f x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons]
    by_cases eq : y = x
    · subst y
      have empty : ∀ z ∈ ys, f z = 0 := fun z m =>
        h z (List.mem_cons_of_mem _ m) (fun e => fresh (e ▸ m))
      rw [sum_zero empty,Int.add_zero]
    · have tail : x ∈ ys := (List.mem_cons.mp hx).resolve_left (Ne.symm eq)
      rw [h y List.mem_cons_self eq,Int.zero_add]
      exact ih unique tail (fun z m => h z (List.mem_cons_of_mem _ m))

/-- 指标表外固定为假，故反演在该表支撑的立方体上逐点成立。 -/
theorem inversion (L : List I) (nd : L.Nodup) (f : (I → Bool) → Int)
    (x : I → Bool) (hx : x ∈ switchCube L) :
    walsh L (walsh L f) x = (2 : Int) ^ L.length * f x := by
  change total L (fun t => walsh L f t * character L x t) = _
  rw [adjoint]
  have kernel (y : I → Bool) : walsh L (character L x) y =
      if ∀ i ∈ L, x i = y i then (2 : Int) ^ L.length else 0 := orthogonal L nd x y
  unfold total
  rw [sum_single (cube_nodup nd) hx]
  · rw [kernel,ite_eq_left (fun _ _ => rfl),Int.mul_comm]
  · intro y hy ne
    have mismatch : ¬ ∀ i ∈ L, x i = y i := by
      intro agree
      apply ne
      funext i
      by_cases m : i ∈ L
      · exact (agree i m).symm
      · exact (cube_off hy m).trans (cube_off hx m).symm
    rw [kernel,ite_eq_right mismatch,Int.mul_zero]

theorem parseval (L : List I) (nd : L.Nodup) (f : (I → Bool) → Int) :
    total L (fun t => walsh L f t * walsh L f t) =
      (2 : Int) ^ L.length * total L (fun x => f x * f x) := by
  rw [adjoint]
  refine Eq.trans ?_ (sum_scale (switchCube L) (fun x => f x * f x) ((2 : Int) ^ L.length))
  apply total_congr
  intro x hx
  rw [inversion L nd f x hx]
  ac_rfl

theorem exists_nonzero {L : List I} {f : (I → Bool) → Int} {t : I → Bool}
    (h : walsh L f t ≠ 0) : ∃ x ∈ switchCube L, f x ≠ 0 := by
  apply Classical.byContradiction
  intro empty
  apply h
  unfold walsh total
  apply sum_zero
  intro x hx
  have hz : f x = 0 := Classical.byContradiction fun ne => empty ⟨x,hx,ne⟩
  rw [hz,Int.zero_mul]

theorem observed {L : List I} {P : (I → Bool) → Prop} {t : I → Bool}
    (h : walsh L (indicator P) t ≠ 0) : ∃ x ∈ switchCube L, P x := by
  obtain ⟨x,m,ne⟩ := exists_nonzero h
  exact ⟨x,m,Classical.byContradiction (fun no => ne (ite_eq_right no))⟩

theorem character_zero (L : List I) (x : I → Bool) :
    character L (fun _ => false) x = 1 := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    unfold character at *
    rw [List.map_cons,List.prod_cons,ih]
    simp [sigma]

/-- 零频系数给出事件的普通计数。 -/
theorem walsh_count (L : List I) (P : (I → Bool) → Prop) :
    walsh L (indicator P) (fun _ => false) = (Sieve.count (switchCube L) P : Int) := by
  simp only [walsh,total,character_zero,Int.mul_one]
  generalize switchCube L = xs
  unfold Sieve.count Sieve.restrictTo
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    by_cases h : P x <;> simp [indicator,h,Int.add_comm]

theorem walsh_add (L : List I) (f g : (I → Bool) → Int) (t : I → Bool) :
    walsh L (fun x => f x + g x) t = walsh L f t + walsh L g t := by
  simp only [walsh,total,Int.add_mul]
  exact sum_add _ _ _

theorem walsh_one (L : List I) (nd : L.Nodup) (t : I → Bool)
    (nz : ∃ i ∈ L, t i = true) : walsh L (fun _ => 1) t = 0 := by
  obtain ⟨i,m,on⟩ := nz
  have mismatch : ¬ ∀ j ∈ L, false = t j := fun agree => Bool.false_ne_true ((agree i m).trans on)
  have h := orthogonal L nd (fun _ => false) t
  rw [ite_eq_right mismatch] at h
  simpa only [walsh,character_zero] using h

theorem walsh_not (L : List I) (nd : L.Nodup) (P : (I → Bool) → Prop)
    (t : I → Bool) (nz : ∃ i ∈ L, t i = true) :
    walsh L (indicator (fun x => ¬ P x)) t = -walsh L (indicator P) t := by
  have eq : (fun x => indicator (fun y => ¬ P y) x + indicator P x) = fun _ => 1 := by
    funext x
    by_cases hx : P x <;> simp [indicator,hx]
  have sum := walsh_add L (indicator (fun x => ¬ P x)) (indicator P) t
  rw [eq,walsh_one L nd t nz] at sum
  omega

/-- 非零频率系数不为零时，事件及其补集都有见证。 -/
theorem observed_both {L : List I} {P : (I → Bool) → Prop} {t : I → Bool}
    (nd : L.Nodup) (nz : ∃ i ∈ L, t i = true) (h : walsh L (indicator P) t ≠ 0) :
    (∃ x ∈ switchCube L, P x) ∧ (∃ x ∈ switchCube L, ¬ P x) := by
  refine ⟨observed h,observed (t := t) ?_⟩
  rw [walsh_not L nd P t nz]
  omega

end Xinghan.SignCube
