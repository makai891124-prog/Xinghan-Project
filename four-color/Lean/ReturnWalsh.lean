import SignedUnion

/-!
# 两次截面的联合保向

任意一张初始实现表，先筛出满足 gate 的轨迹。
在同一个起点读取两次方向，按任意一组位求两端字符的相关和。
对频率再求和，就能数出所有指定位同时复原的起点。
-/

namespace Xinghan.ReturnWalsh

open Classical
open Xinghan.Fixed (switchCube)
open Xinghan.SignCube (character total)
open Xinghan.Sieve (count restrictTo)

variable {I X : Type}

noncomputable def corr (L : List I) (xs : List X) (gate : X → Prop)
    (a b : X → I → Bool) (t : I → Bool) : Int :=
  ((restrictTo xs gate).map fun x => character L t (a x) * character L t (b x)).sum

theorem sum_gate (xs : List X) (P : X → Prop) (w : Int) :
    (xs.map (fun x => if P x then w else 0)).sum = w * (count xs P : Int) := by
  induction xs with
  | nil => simp [count,restrictTo]
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    by_cases h : P x <;> simp [count,restrictTo,h,Int.mul_add,Int.add_comm]

theorem zero_corr (L : List I) (xs : List X) (gate : X → Prop) (a b : X → I → Bool) :
    corr L xs gate a b (fun _ => false) = (count xs gate : Int) := by
  rw [corr]
  have sum := sum_gate (restrictTo xs gate) (fun _ => True) 1
  rw [Sieve.count_all (fun _ _ => trivial)] at sum
  simpa only [SignCube.character_zero,ite_true,Int.one_mul,count] using sum

/-- 频率表与起点表交换求和，点态正交只筛选出同一起点同时保向的情形。 -/
theorem diagonal {L : List I} (nd : L.Nodup) (xs : List X) (gate : X → Prop)
    (a b : X → I → Bool) :
    total L (corr L xs gate a b) = (2 : Int)^L.length *
      (count xs (fun x => gate x ∧ ∀ i ∈ L, a x i = b x i) : Int) := by
  let f := fun t x => character L t (a x) * character L t (b x)
  have ker (x : X) : total L (fun t => f t x) =
      if ∀ i ∈ L, a x i = b x i then (2 : Int)^L.length else 0 := by
    refine Eq.trans ?_ (SignCube.orthogonal L nd (a x) (b x))
    apply SignCube.total_congr
    intro t _
    unfold f
    rw [SignCube.character_swap L t (a x),SignCube.character_swap L t (b x)]
  rw [← Sieve.count_restrict xs gate (fun x => ∀ i ∈ L, a x i = b x i)]
  refine (SignCube.sum_swap (switchCube L) (restrictTo xs gate) f).trans ?_
  refine Eq.trans ?_ (sum_gate (restrictTo xs gate)
    (fun x => ∀ i ∈ L, a x i = b x i) ((2 : Int)^L.length))
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  refine (ker x).trans ?_
  by_cases h : ∀ i ∈ L, a x i = b x i <;> simp [h]

theorem positive_iff {L : List I} (nd : L.Nodup) (xs : List X) (gate : X → Prop)
    (a b : X → I → Bool) :
    0 < total L (corr L xs gate a b) ↔ ∃ x ∈ xs, gate x ∧ ∀ i ∈ L, a x i = b x i := by
  rw [diagonal nd]
  constructor
  · intro pos
    apply byContradiction
    intro empty
    rw [Sieve.count_none (fun x m g => empty ⟨x,m,g⟩)] at pos
    simp at pos
  · rintro ⟨x,m,yes⟩
    have good : 0 < count xs (fun y => gate y ∧ ∀ i ∈ L, a y i = b y i) :=
      List.length_pos_of_mem (Clauses.mem_restrict.mpr ⟨m,yes⟩)
    exact Int.mul_pos (Int.pow_pos (by decide)) (by omega)

theorem sum_nonneg {ys : List X} {f : X → Int} (h : ∀ y ∈ ys, 0 ≤ f y) :
    0 ≤ (ys.map f).sum := by
  induction ys with
  | nil => exact Int.le_refl _
  | cons y ys ih =>
    rw [List.map_cons,List.sum_cons]
    exact Int.add_nonneg (h _ List.mem_cons_self) (ih fun i m => h i (List.mem_cons_of_mem _ m))

theorem has_zero (L : List I) : (fun _ => false) ∈ switchCube L := by
  induction L with
  | nil => exact List.mem_singleton_self _
  | cons i L ih => exact List.mem_append.mpr (.inl ih)

theorem sum_positive {ys : List X} {f : X → Int}
    (nn : ∀ y ∈ ys, 0 ≤ f y) (pos : ∃ x ∈ ys, 0 < f x) : 0 < (ys.map f).sum := by
  induction ys with
  | nil => simp at pos
  | cons y ys ih =>
    have tail := fun i m => nn i (List.mem_cons_of_mem _ m)
    rw [List.map_cons,List.sum_cons]
    obtain ⟨x,m,k⟩ := pos
    rcases List.mem_cons.mp m with rfl|m
    · exact Int.add_pos_of_pos_of_nonneg k (sum_nonneg tail)
    · exact Int.add_pos_of_nonneg_of_pos (nn _ List.mem_cons_self) (ih tail ⟨x,m,k⟩)

variable {L : List I} {xs : List X} {gate : X → Prop} {a b : X → I → Bool}

theorem nonneg_wins (nd : L.Nodup) (live : ∃ x ∈ xs, gate x)
    (nn : ∀ t ∈ switchCube L, (∃ i ∈ L, t i = true) → 0 ≤ corr L xs gate a b t) :
    ∃ x ∈ xs, gate x ∧ ∀ i ∈ L, a x i = b x i := by
  obtain ⟨x,m,k⟩ := live
  have good : 0 < count xs gate := List.length_pos_of_mem (Clauses.mem_restrict.mpr ⟨m,k⟩)
  have pos : 0 < corr L xs gate a b (fun _ => false) := by rw [zero_corr]; omega
  apply (positive_iff nd xs gate a b).mp
  apply sum_positive _ ⟨_,has_zero L,pos⟩
  intro t mt
  by_cases h : ∃ i ∈ L, t i = true
  · exact nn t mt h
  have eq : t = fun _ => false := by
    funext i
    by_cases mi : i ∈ L
    · exact Bool.eq_false_iff.mpr (fun e => h ⟨i,mi,e⟩)
    · exact Fixed.cube_off mt mi
  rw [eq]
  omega

/-- 若存在有效轨迹却没有联合保向，至少一个真正的非空方向严格负相关。 -/
theorem negative (nd : L.Nodup) (live : ∃ x ∈ xs, gate x)
    (miss : ∀ x ∈ xs, gate x → ¬ ∀ i ∈ L, a x i = b x i) :
    ∃ t ∈ switchCube L, (∃ i ∈ L, t i = true) ∧ corr L xs gate a b t < 0 := by
  apply byContradiction
  intro no
  obtain ⟨x,m,k,h⟩ := nonneg_wins (a := a) (b := b) nd live
    (fun t mt nz => Int.not_lt.mp fun lt => no ⟨t,mt,nz,lt⟩)
  exact miss x m k h


theorem disagreement (L : List I) (xs : List X) (gate : X → Prop)
    (a b : X → I → Bool) (t : I → Bool) :
    corr L xs gate a b t = (count xs gate : Int) -
      2 * (count xs (fun x => gate x ∧ character L t (a x) ≠ character L t (b x)) : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold corr count restrictTo at *
    by_cases h : gate x
    · rcases SignCube.character_sign L t (a x) with ha|ha <;>
        rcases SignCube.character_sign L t (b x) with hb|hb <;>
          simp [h,ha,hb,ih] <;> omega
    · simp [h,ih]

theorem negative_iff (L : List I) (xs : List X) (gate : X → Prop)
    (a b : X → I → Bool) (t : I → Bool) :
    corr L xs gate a b t < 0 ↔
      count xs gate < 2 * count xs (fun x => gate x ∧ character L t (a x) ≠ character L t (b x)) := by
  rw [disagreement]
  omega

/-- 一组位的合并方向在严格超过半数的有效起点上变号。 -/
theorem majority (nd : L.Nodup) (live : ∃ x ∈ xs, gate x)
    (miss : ∀ x ∈ xs, gate x → ¬ ∀ i ∈ L, a x i = b x i) :
    ∃ t ∈ switchCube L, (∃ i ∈ L, t i = true) ∧
      count xs gate < 2 * count xs (fun x => gate x ∧ character L t (a x) ≠ character L t (b x)) := by
  obtain ⟨t,m,n,h⟩ := negative nd live miss
  exact ⟨t,m,n,(negative_iff _ _ _ _ _ _).mp h⟩

theorem sub_character {K : List I} (nd : K.Nodup) (sub : L.Sublist K)
    (t : I → Bool) (off : ∀ i ∈ K, i ∉ L → t i = false) (x : I → Bool) :
    character K t x = character L t x := by
  induction sub with
  | slnil => rfl
  | @cons A B i sub ih =>
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    change SignCube.sigma (t i) (x i) * character B t x = _
    rw [off i List.mem_cons_self (fun h => fresh (sub.subset h)),
      ih nd' (fun j m => off j (List.mem_cons_of_mem _ m))]
    simp [SignCube.sigma]
  | @cons_cons A B i sub ih =>
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    have ht (j) (m : j ∈ B) (o : j ∉ A) : t j = false := by
      apply off j (List.mem_cons_of_mem _ m)
      intro h
      exact o ((List.mem_cons.mp h).resolve_left (fun eq => fresh (eq ▸ m)))
    change SignCube.sigma (t i) (x i) * character B t x =
      SignCube.sigma (t i) (x i) * character A t x
    rw [ih nd' ht]


open Xinghan.SignCube (indicator response)
open Xinghan.Clauses (Event Avoids)

theorem sum_guard (xs : List X) (g : X → Prop) (h : X → Int) :
    ((restrictTo xs g).map h).sum = (xs.map fun x => if g x then h x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold restrictTo at *
    by_cases e : g x <;> simp [e,ih]

theorem sum_diff (ys : List X) (f g : X → Int) :
    (ys.map f).sum - (ys.map g).sum = (ys.map fun y => f y - g y).sum := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons,List.sum_cons,← ih]
    omega

/-- 当初态是整个开关立方体时，可用两张终态符号的事件表在初态取容斥差。
    允许只观察初态全部位中的一部分。 -/
theorem ie_corr {K : List I} (nd : K.Nodup) (all : ∀ i, i ∈ K)
    (sub : L.Sublist K) {t : I → Bool} (mt : t ∈ switchCube L)
    (gate : (I → Bool) → Prop) (b : (I → Bool) → I → Bool) (P N : List (Event I))
    (p : ∀ x, Avoids P x ↔ gate x ∧ character L t (b x) = 1)
    (n : ∀ x, Avoids N x ↔ gate x ∧ character L t (b x) = -1) :
    corr L (switchCube K) gate id b t = response K t P - response K t N := by
  rw [corr,sum_guard,SignCube.response_eq nd all,SignCube.response_eq nd all]
  unfold SignCube.walsh total
  rw [sum_diff]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [sub_character nd sub t (fun _ _ h => Fixed.cube_off mt h) x]
  rcases SignCube.character_sign L t (b x) with e|e <;>
    by_cases g : gate x <;> simp [id,indicator,p,n,e,g]

end Xinghan.ReturnWalsh
