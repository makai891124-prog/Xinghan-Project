import SignedUnion
import Matched

/-!
# 删去冗余见证后仍保留每个出口与全部频率

对任意有限阻挡表先保留一个不可删减的子表，无须假设原表覆盖全集。
零频检测是否有出口。非空方向的非零读数恰好检测是否兼有出口和阻挡。
-/

namespace Xinghan.SignCube

open Xinghan.Clauses (Event Fires Avoids Exit Irredundant)
open Xinghan.Fixed (switchCube cube_total)
open Classical
variable {I : Type} {L : List I}

theorem thin_table (T : List (Event I)) :
    ∃ K, K.Sublist T ∧ K.Nodup ∧ Irredundant K ∧ ∀ σ, Avoids K σ ↔ Avoids T σ := by
  by_cases done : Irredundant T
  · obtain ⟨K,sub,nd,mem⟩ := Clauses.select_unique T (fun _ => True)
    refine ⟨K,sub,nd,?_,fun σ => ?_⟩
    · intro E h
      obtain ⟨σ,f,g⟩ := done E (sub.subset h)
      exact ⟨σ,f,fun F k => g F (sub.subset k)⟩
    · exact ⟨fun a F m => a F ((mem F).mpr ⟨m,trivial⟩),
        fun a F m => a F (sub.subset m)⟩
  obtain ⟨E,none⟩ := not_forall.mp done
  have m : E ∈ T := byContradiction (fun out => none (fun h => (out h).elim))
  obtain ⟨R,sub,_,mem⟩ := Clauses.select_unique T (fun F => F ≠ E)
  have short : R.length < T.length := by
    apply Nat.lt_of_not_le
    intro le
    have same := sub.eq_of_length_le le
    exact ((mem E).mp (same.symm ▸ m)).2 rfl
  have keep (σ) : Avoids R σ ↔ Avoids T σ := by
    refine ⟨?_,fun a F k => a F (sub.subset k)⟩
    intro away F k fire
    have only (G) (n : G ∈ T) (g : Fires G σ) : G = E :=
      byContradiction (fun ne => away G ((mem G).mpr ⟨n,ne⟩) g)
    exact none (fun _ => ⟨σ,only F k fire ▸ fire,only⟩)
  obtain ⟨K,part,nd,ir,preserves⟩ := thin_table R
  exact ⟨K,part.trans sub,nd,ir,fun σ => (preserves σ).trans (keep σ)⟩
termination_by T.length
decreasing_by exact short

theorem response_congr (nd : L.Nodup) (all : ∀ i, i ∈ L)
    {K T : List (Event I)} (eq : ∀ σ, Avoids K σ ↔ Avoids T σ) (t : I → Bool) :
    response L t K = response L t T := by
  rw [response_eq nd all,response_eq nd all,show Avoids K = Avoids T from
    funext fun σ => propext (eq σ)]

theorem thin_spectrum (nd : L.Nodup) (all : ∀ i, i ∈ L) (T : List (Event I)) :
    ∃ K, K.Sublist T ∧ K.Nodup ∧ Irredundant K ∧
      (∀ σ, Avoids K σ ↔ Avoids T σ) ∧ ∀ t, response L t K = response L t T := by
  obtain ⟨K,sub,unique,ir,preserves⟩ := thin_table T
  exact ⟨K,sub,unique,ir,preserves,response_congr nd all preserves⟩

theorem response_positive (nd : L.Nodup) (all : ∀ i, i ∈ L) (T : List (Event I)) :
    0 < response L (fun _ => false) T ↔ Exit T := by
  constructor
  · intro pos
    exact response_exit nd all (Ne.symm (Int.ne_of_lt pos))
  · rintro ⟨σ,ok⟩
    rw [response_count nd all]
    have m : σ ∈ Sieve.restrictTo (switchCube L) (Avoids T) :=
      Clauses.mem_restrict.mpr ⟨cube_total all σ,ok⟩
    have pos : 0 < Sieve.count (switchCube L) (Avoids T) := List.length_pos_of_mem m
    omega

/-- 给定一份出口和一份阻挡，某个非零系数的符号字符必将这两份实现区分开。 -/
theorem response_separates (nd : L.Nodup) (all : ∀ i, i ∈ L)
    {T : List (Event I)} {x y : I → Bool} (hx : Avoids T x) (hy : ¬ Avoids T y) :
    ∃ t, character L t x ≠ character L t y ∧ response L t T ≠ 0 := by
  apply byContradiction
  intro none
  let f := indicator (Avoids T)
  have same : walsh L (walsh L f) x = walsh L (walsh L f) y := by
    refine total_congr fun t _ => ?_
    rw [character_swap L x t,character_swap L y t]
    by_cases eq : character L t x = character L t y
    · rw [eq]
    · have zero : response L t T = 0 := byContradiction (fun ne => none ⟨t,eq,ne⟩)
      rw [response_eq nd all] at zero
      simp only [f,zero,Int.zero_mul]
  rw [inversion L nd f x (cube_total all x),inversion L nd f y (cube_total all y)] at same
  have fx : f x = 1 := by simp [f,indicator,hx]
  have fy : f y = 0 := by simp [f,indicator,hy]
  rw [fx,fy,Int.mul_one,Int.mul_zero] at same
  exact (Int.ne_of_gt (Int.pow_pos (by decide : (0 : Int) < 2))) same

theorem response_mixed (nd : L.Nodup) (all : ∀ i, i ∈ L) (T : List (Event I)) :
    (∃ t, (∃ i ∈ L, t i = true) ∧ response L t T ≠ 0) ↔
      (∃ x, Avoids T x) ∧ (∃ y, ¬ Avoids T y) := by
  constructor
  · rintro ⟨t,nz,coef⟩
    rw [response_eq nd all] at coef
    obtain ⟨⟨x,_,hx⟩,⟨y,_,hy⟩⟩ := observed_both nd nz coef
    exact ⟨⟨x,hx⟩,y,hy⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    obtain ⟨t,diff,coef⟩ := response_separates nd all hx hy
    refine ⟨t,?_,coef⟩
    apply byContradiction
    intro no
    have zero : t = fun _ => false := by
      funext i
      cases eq : t i with
      | false => rfl
      | true => exact (no ⟨i,all i,eq⟩).elim
    exact diff (by rw [zero,character_zero,character_zero])


/-- 比较所有带符号读数正好等于逐一比较所有选择的出口状态。 -/
theorem response_ext_iff (nd : L.Nodup) (all : ∀ i, i ∈ L) (K T : List (Event I)) :
    (∀ t, response L t K = response L t T) ↔ (∀ σ, Avoids K σ ↔ Avoids T σ) := by
  refine ⟨?_,response_congr nd all⟩
  intro eq σ
  have transforms : walsh L (indicator (Avoids K)) = walsh L (indicator (Avoids T)) := by
    funext t
    rw [← response_eq nd all,← response_eq nd all,eq]
  have h := congrArg (fun f => walsh L f σ) transforms
  change walsh L (walsh L (indicator (Avoids K))) σ =
    walsh L (walsh L (indicator (Avoids T))) σ at h
  rw [inversion L nd _ σ (cube_total all σ),inversion L nd _ σ (cube_total all σ)] at h
  have nz : (2 : Int) ^ L.length ≠ 0 := Int.ne_of_gt (Int.pow_pos (by decide))
  by_cases a : Avoids K σ <;> by_cases b : Avoids T σ <;>
    simp [indicator,a,b,nz,Ne.symm nz] at h ⊢

theorem response_zero_iff (nd : L.Nodup) (all : ∀ i, i ∈ L) (T : List (Event I)) :
    (∀ t, response L t T = 0) ↔ ¬ Exit T := by
  constructor
  · intro zero ex
    have pos := (response_positive nd all T).mpr ex
    rw [zero] at pos
    exact (Int.lt_irrefl 0) pos
  · exact fun bad _ => byContradiction (fun ne => bad (response_exit nd all ne))

/-- 当每条事件都拥有私有见证时，存在非空方向的信号恰好要求有出口且表非空。
    若省略私有见证，空事件可以把一张无阻挡的表伪装成非空表。 -/
theorem response_irredundant (nd : L.Nodup) (all : ∀ i, i ∈ L)
    {K : List (Event I)} (ir : Irredundant K) :
    (∃ t, (∃ i ∈ L, t i = true) ∧ response L t K ≠ 0) ↔ Exit K ∧ K ≠ [] := by
  rw [response_mixed nd all]
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨y,h⟩ rfl
    exact h (by simp [Avoids])
  · intro nonempty
    obtain ⟨E,m⟩ : ∃ E, E ∈ K := by
      cases K with
      | nil => exact (nonempty rfl).elim
      | cons E K => exact ⟨E,by simp⟩
    obtain ⟨σ,f,_⟩ := ir E m
    exact ⟨σ,fun a => a E m f⟩

end Xinghan.SignCube
