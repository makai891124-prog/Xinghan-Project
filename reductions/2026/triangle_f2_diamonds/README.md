# $\mathbb{F}_2$ 奇偶超平面、三色菱形分解与四比特装箱构造

公开研究附录 · 2026 年 12 月

研究台为 `triangle-log-saving`，对应问题为中心 $N = 16814$、前 $166$ 个素数（$p \le 983$）下的 175 行二次剩余符号恢复构造（`L-triangle-log-saving-oe01`）。原创构造算法、分析与复核程序按仓库根目录 [MIT License](../../../LICENSE) 提供，说明文档按 [CC BY 4.0](../../../LICENSE-DOCS.md) 提供。`export_tables.py` 与 `generate_lean_template.py` 沿用的 `Je01` / `Jr11` / `Jg13` Lean 分块与校验接口源自 [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs)（Apache License 2.0）。

**结论性质：阶段性构造与算法框架（主问题仍开放）。** 本附录完整验证了中心 $N = 16814$ 的 $\mathbb{F}_2$ 奇偶零空间阶梯、16 原子直方图、三色对称菱形分解、有向 `(BIG, CH)` Hall 容量二分、以及 `L1` 层（$K_4$-free 父图、`geom_l1 = 0`、`xor_l1 = 0`）的确定性求解。`L2` 层在 4 比特原子约束下的完整 175 行无冲突装箱证书仍在探索中，尚未形成完整 Lean 证明，也没有向平台提交未验证答案。

## 与《算术与观测》的联系

本问题将 171 个满足 $q > N/2$ 且 $q, N-q$ 均为奇素数的中心素数编码为 $\mathbb{F}_2$ 矩阵的列（全 1 行加前 $k$ 个素数的勒让德符号行）。这与星汉计划新辑中“投影矩阵的秩判据”（`Hpo18mProjectionRank`）、“符号切割”（`Hpx24mSignCut`）以及第 27 轮[换轴实验](../../../arithmetic/r27swap.md)直接呼应：同一组素数随观察基数收缩，其奇偶零空间维数呈阶梯跃升：

| 参照构造 | 中心 $N$ | 点数 $|Q|$ | 小素数个数（上限） | $\mathbb{F}_2$ 秩 | 零空间维数 | Venn 原子数 |
|---|---:|---:|---|---:|---:|---:|
| `Jr11` | 16814 | 171 | 169（$p \le 1009$） | 169 | 2 | 4 |
| `Jg13` | 16814 | 171 | 167（$p \le 991$） | 168 | 3 | 8 |
| `Oe01`（本附录） | 16814 | 171 | 166（$p \le 983$） | 167 | 4 | 16 |

`Oe01` 的 4 维零空间基 `H_perp`（记录于 [oe01_atoms.json](oe01_atoms.json)）把 171 个点精确划分到 16 个 4 比特原子中，直方图为：

`[12, 10, 11, 15, 10, 14, 10, 9, 10, 12, 10, 11, 10, 9, 12, 6]`

## 核心数学发现与构造

1. **三色对称 4 点原子-`0` 菱形恒等式**。
   将 12 个原子 `0` 点配对放入三色 `CH` 顶点的三个菱形中心 $\{a_0, a_1\} \subset \mathrm{CH}[0]$、$\{b_0, b_1\} \subset \mathrm{CH}[1]$、$\{c_0, c_1\} \subset \mathrm{CH}[2]$（构成 6 个单点父行 `unc = {0}` 与 12 条大小 2 的子行），并在颜色 `2 \ {c0, c1}` 与 `0 \ {a0, a1}` 中各放置一对双配对内樱桃（原子取自 `{3, 5, 9, 14}` 中两个不同值，各占 12 点），其余由 15 组常规 `[γ, γ]` 对与 1 组零异或三元组组成，共 41 棵常规樱桃（82 条二元子行）和 36 个纯点。行预算恰为 $26 + 12 + 82 + 55 = 175$，点数恰为 $12 + 123 + 36 = 171$，且每个颜色类内进入 `BIG[c]` 的全部元素总异或和恒等于 `0`。
2. **有向 `(BIG, CH)` Hall 容量二分**。
   在 `B444`（每色 4 个 `BIG` 父点）结构下，`nP = 25`（`CH = [5, 4, 4]`）经过 $K_4$-free 二分（扣减 4 条）与 `BIG[2]` 的 4 个双樱桃父点占用（至多 8 条）后，`(BIG[2], CH[1])` 仅剩 $16 - 4 - 8 = 4$ 条可用边；扩充一个 `CH` 顶点至 `nP = 26`（`CH = [5, 5, 4]`）即可将全部 6 个有向 `(BIG, CH)` 块最紧剩边提升至至少 $20 - 4 - 8 = 8$ 条，并结合精确的 Hall 容量过滤器与非对称 `ow_dom`（当 `u ∈ BIG` 时强制 `o1, o2 ∈ CH`），消除 `(BIG, BIG)` 禁边。
3. **淬火机制与 `L1` 层稳定命中**。
   早期对 ~400 自由度采用低惩罚权重引发热沸腾（`geom_l1` 无法归零）。恢复淬火权重 `80 / 60 / 120 / 140`（`xor` 权重 `18 × popcount`、`T: 14.0 → 0.08`），辅以保持 `geom_l1 = 0` 的 `XOR-SA` 与 `run_parent_bfs`，使 `nP26_D3_B444_C554_c47` 的 `L1` 自测可在约 2.71 秒内达成 `geom_l1 = 0, xor_l1 = 0, pure_tris = 64`（见 `diamond_l1_solver.cpp --l1-self-test`）。
4. **`L2` 层的 4 比特 König 零异或相变门槛**。
   对 `B444` 的 `kp = 5` 父行，在 4 比特原子下要求 $k_p - 1 = 4$ 个独立集同时满足 4 比特异和为 `0`，单次边着色命中概率骤降至 $(1/16)^4 = 1/65536$；对比而言，`Jr11` 全部 28 个父点中 27 个为 `BIG` 父点且 `kp ∈ {1, 2, 3, 4}`（`kp = 1: 4, kp = 2: 7, kp = 3: 15, kp = 4: 1, kp = 5: 0`）。当 `kp = 3` 时该概率为 $(1/16)^2 = 1/256$（比 `kp = 5` 高 256 倍）。后续突破路线包括：降低 `BIG` 父点的 `kp` 至 `{2, 3}` 同时抑制 `(BIG, BIG)` 禁边代价，或在保持几何 `geom_l1 = 0` 的前提下对纯点与 `[γ, γ]` 对开放原子标签交换。

## 文件与复核

- [oe01_atoms.json](oe01_atoms.json)：$N = 16814$ 的 171 个素数、166 个小素数、4 维零空间基 `H_perp`、原子标签与直方图。
- [check_f2_diamonds.py](check_f2_diamonds.py)：仅用 Python 3.10+ 标准库的精确复算脚本，检验 $\mathbb{F}_2$ 秩、零空间阶梯、三色菱形 budget、Hall 二分与 König 概率标度。
- [diamond_l1_solver.cpp](diamond_l1_solver.cpp)：C++20 求解器（含 `--l1-self-test` 确定性 `L1` 自测、König `L2` 装箱与全套 175 行验证器）。
- [export_tables.py](export_tables.py)：精确有理左逆、4 维 LLL + Babai 零空间约化、`digitOK`/`rootTest`/`splitTable`/`screen` 导出与预检脚本。
- [generate_lean_template.py](generate_lean_template.py)：按 `Jr11` 参数化架构从导出表生成 `Oe01.lean` 与分片 Lean 模块的模板生成器。

在仓库根目录复核：

```sh
python -X utf8 reductions/2026/triangle_f2_diamonds/check_f2_diamonds.py
g++ -O3 -std=c++20 -Wall -Wextra -pthread reductions/2026/triangle_f2_diamonds/diamond_l1_solver.cpp -o /tmp/diamond_l1_solver
/tmp/diamond_l1_solver --l1-self-test
rm -f /tmp/diamond_l1_solver
```

## 开放边界

`L-triangle-log-saving-oe01` 仍未取得满足全套 175 行约束（含 `pairTest`、`rootTest`、`screen`、`sparse_null` 及两素数满秩 `171`）的 `L2` 证书。本目录仅公开已验证的代数结构、预处理管线与 `L1` 求解算法，不含任何 `sorry` 占位或未核验提交。
