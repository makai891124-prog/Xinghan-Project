import Mathlib

/-!
# 星汉计划 · 局部 Frobenius 谱窗口上界与二次对偶 Hilbert 偶次支配

本文件为星汉计划（`Xinghan-Project`）`算术与观测` 主线的独立形式化附录，仅依赖 `Mathlib`
（Lean 4.36.0，标准三公理 `[propext, Classical.choice, Quot.sound]`，零 `sorry`）。

收录两部分与“局部观测谱预算”及“奇偶折叠生成级数”直接衔接的定理：
1. **局部 Weil–Deligne 单值块与酉自对偶 Frobenius 谱窗口**：
   - `isometry_eigenvalue_norm_one`：赋范空间上任何等距算子的非零特征向量必具有单位模特征值 `‖μ‖ = 1`；
   - `monodromy_extremal_exponent_cancel`：单值幂零块两端指标 `j` 与 `m - 1 - j` 的中心化权指数精确互为相反数；
   - `unitary_self_dual_spectral_bound` 与 `unramified_strict_spectral_gap`：满足局部配对预算 `‖μ‖ ^ 2 ≤ q`
     的酉自对偶单值块特征值一致受控于谱窗口 `‖μ‖ ≤ √q`，且无单值分叉（`‖μ‖ = 1`、`1 < q`）时严格落在窗口内部 `‖μ‖ < √q`。
2. **二次对偶 Hilbert 级数互逆消去与偶次折叠支配**：
   - `euler_parity_factor_sq`：交换环形式幂级数中奇偶对称线性因子乘积 `(1 - X ^ d) * (1 + X ^ d) = 1 - X ^ (2 * d)`
     精确消去全部奇数阶交叉项；
   - `koszul_even_fold_eq_mul` 与 `koszul_even_fold_coeff_ge`：若分次字空间级数 `A` 与交错锥级数 `J` 满足
     `A * J = 1`，且正号偶次折叠级数 `G` 满足 `G * J = S`，则恒有 `G = S * A`；进一步当 `S` 首项为 `1`
     且 `S`、`A` 系数非负时，每一阶系数均满足无条件支配界 `coeff n A ≤ coeff n G`。
-/

noncomputable section
namespace Xinghan.FrobeniusSpectralWindow

open scoped Classical

/-- 赋范线性空间上任何线性等距算子的非零特征向量对应特征值模长恒为 `1`。 -/
theorem isometry_eigenvalue_norm_one
    {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (U : E →ₗᵢ[𝕜] E) {v : E} {μ : 𝕜} (hv : norm v ≠ 0) (heig : U v = μ • v) :
    ‖μ‖ = 1 := by
  have h1 : ‖U v‖ = ‖v‖ := U.norm_map v
  rw [heig, norm_smul] at h1
  exact mul_right_cancel₀ hv (h1.trans (one_mul ‖v‖).symm)

/-- 长度为 `m` 的单值幂零块中，对称位置 `j` 与 `m - 1 - j`（`j < m`）的中心化整数权之和恒为零。 -/
theorem monodromy_extremal_exponent_cancel {m j : ℕ} (hj : j < m) :
    (2 * (j : ℤ) - ((m : ℤ) - 1)) + (2 * (((m - 1 - j : ℕ) : ℤ)) - ((m : ℤ) - 1)) = 0 := by
  omega

/-- 满足局部自对偶配对预算 `‖μ‖ ^ 2 ≤ q` 的复 Frobenius 特征值必落在 `√q` 谱窗口内。 -/
theorem unitary_self_dual_spectral_bound {μ : ℂ} {q : ℝ}
    (hpair : ‖μ‖ ^ 2 ≤ q) :
    ‖μ‖ ≤ Real.sqrt q := by
  rw [← Real.sqrt_sq (norm_nonneg μ)]
  exact Real.sqrt_le_sqrt hpair

/-- 当局部剩余域基数 `1 < q` 且单值幂零算子退化为零（纯权 `‖μ‖ = 1`）时，特征值严格位于 `√q` 边界内部。 -/
theorem unramified_strict_spectral_gap {μ : ℂ} {q : ℝ}
    (hq : 1 < q) (hpure : ‖μ‖ = 1) :
    ‖μ‖ < Real.sqrt q := by
  rw [hpure]
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ < Real.sqrt q := Real.sqrt_lt_sqrt (by norm_num) hq

/-- 交换环形式幂级数中的奇偶线性因子乘积恒等式：`(1 - X ^ d) * (1 + X ^ d) = 1 - X ^ (2 * d)`。 -/
theorem euler_parity_factor_sq {R : Type*} [CommRing R] (d : ℕ) :
    ((1 : PowerSeries R) - PowerSeries.X ^ d) * (1 + PowerSeries.X ^ d) =
      1 - PowerSeries.X ^ (2 * d) := by
  calc
    ((1 : PowerSeries R) - PowerSeries.X ^ d) * (1 + PowerSeries.X ^ d)
        = 1 - (PowerSeries.X ^ d) ^ 2 := by ring
    _ = 1 - PowerSeries.X ^ (2 * d) := by rw [← pow_mul, mul_comm d 2]

/-- 若分次生成级数满足二次互逆关系 `A * J = 1` 及折叠关系 `G * J = S`，则 `G = S * A`。 -/
theorem koszul_even_fold_eq_mul {R : Type*} [CommRing R]
    {A J G S : PowerSeries R} (hAJ : A * J = 1) (hGJ : G * J = S) :
    G = S * A := by
  calc
    G = G * 1 := (mul_one G).symm
    _ = G * (J * A) := by rw [mul_comm J A, hAJ]
    _ = (G * J) * A := (mul_assoc G J A).symm
    _ = S * A := by rw [hGJ]

/-- 当 `S` 的常数项为 `1` 且 `S`、`A` 各阶系数均非负时，`G = S * A` 的每一阶系数无条件支配 `A`。 -/
theorem koszul_even_fold_coeff_ge
    {A J G S : PowerSeries ℝ}
    (hAJ : A * J = 1) (hGJ : G * J = S)
    (hS0 : PowerSeries.coeff 0 S = 1)
    (hS_nonneg : ∀ i, 0 ≤ PowerSeries.coeff i S)
    (hA_nonneg : ∀ j, 0 ≤ PowerSeries.coeff j A)
    (n : ℕ) :
    PowerSeries.coeff n A ≤ PowerSeries.coeff n G := by
  have hG : G = S * A := koszul_even_fold_eq_mul hAJ hGJ
  rw [hG, PowerSeries.coeff_mul]
  have hmem : ((0 : ℕ), n) ∈ Finset.HasAntidiagonal.antidiagonal n := by simp
  have hsingle : PowerSeries.coeff 0 S * PowerSeries.coeff n A ≤
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, PowerSeries.coeff p.1 S * PowerSeries.coeff p.2 A := by
    refine Finset.single_le_sum
      (f := fun p : ℕ × ℕ => PowerSeries.coeff p.1 S * PowerSeries.coeff p.2 A)
      (fun p _ => mul_nonneg (hS_nonneg p.1) (hA_nonneg p.2)) hmem
  simpa [hS0] using hsingle

end Xinghan.FrobeniusSpectralWindow
end
