# Harish-Chandra 余特征抛物滤过、超度量 Cartan 斜率与 Bruhat–Tits 公寓校准 (`hc_cocharacter_apartment`)

本模块包含一般非阿基米德（超度量）赋范域上矩阵余特征抛物滤过等价性、$K$-Cartan 子式斜率极限提取、Bruhat–Tits 公寓紧致群校准以及跨宇宙基数阻碍定理的完整纯 `Mathlib` 形式化证明（`1820+` 行 Lean 4，零 `sorry`，仅依赖标准三公理 `propext`、`Classical.choice`、`Quot.sound`）与 Python 精确有理数/$p$-进赋值核验脚本。

## 核心内容

1. **`HcCocharacterApartment.lean`**
   - **`hc_cocharacter_filtrations_apartment`（第一部分：抛物滤过与 Levi 极限共轭）**：在任意非平凡赋范域 $F$ 的闭子群 $G \le \mathrm{GL}_n(F)$ 中，元素 $g \in G$ 保持余特征 `co(A, w, s) = A diag(s^{w_i}) A⁻¹` 的权滤过 `fil(A, w, k)`，当且仅当 $s \to 0$ 时共轭收缩极限 `co(A, w, s) g co(A, w, s)⁻¹` 在 $G$ 中收敛到 Levi 分量 $h \in G$；且同滤过余特征 `fil(A, w) = fil(B, z)` 在 $G$ 内严格共轭。
   - **`hc_cocharacter_filtrations_apartment`（第二部分：超度量 Cartan 斜率提取与公寓共轭）**：在超度量赋范域 $F$ 上，若环面特征矩阵 $\chi \in \mathbb{Z}^{n \times r}$ 在同宇宙交换 $F$-代数上诱导单射，则 $\chi$ 的行张成满格 $\mathbb{Z}^r$；对紧集 $K \subseteq \mathrm{GL}_n(F)$ 的任意渐近 Cartan 分解 `co(A, w, π^{-k}) = left_k · diag(π^{⟨χ_i, lam_k⟩}) · right_k`：
     - 借助 $\bigwedge^m F^n$ 外幂复合子式（Cauchy–Binet 公式）与紧集范数上下界证明斜率一致有界 $|lam_{k,j}/k| \le C$；
     - 抽取子列使 `left(σ_k) → i ∈ K` 且 `lam(σ_k)/σ_k → -d ∈ ℤ^r`，给出权置换 $\langle \chi_u, d\rangle = w_{e(u)}$、滤过恒等 `fil(i, ⟨χ, d⟩) = fil(A, w)`、闭群 $G \supseteq K$ 内的环面对角化共轭，以及紧群不动公寓集校准 $Y \in i \cdot \mathrm{range}(p)$。
   - **`subsingleton_algebra_of_no_embedding` & `torus_injectivity_vacuous_of_no_embedding`**：严格形式化跨宇宙量化基数阻碍——若检验 $F$-代数被限制在基数严格小于 `#F` 的低宇宙 `Type v` 中，则每个交换 $F$-代数均退化为 `Subsingleton`，使环面单射条件对零矩阵 $\chi = 0$ 亦空真成立而 $\mathrm{span}_{\mathbb{Z}}(\mathrm{range}\,\chi) = \bot \neq \top$。
2. **`check_hc_apartment.py`**
   - 在 $\mathbb{Q}$ 上精确检验 $n=3$ 抛物余特征滤过等价性、Levi 极限收敛与同滤过共轭恒等式；
   - 在 $\mathbb{Q}_5$ 精确有理子群上通过 1/2/3 阶子式最小 $5$-进赋值恢复有限 $k$ 下的精确 Cartan 指数 `lam_k = (-3k - 2, 1, 2k + 1)` 及 $O(1/k)$ 斜率极限收敛 `2/k → 0`。

## 运行核验

```bash
python3 -X utf8 reductions/2026/hc_cocharacter_apartment/check_hc_apartment.py
```
