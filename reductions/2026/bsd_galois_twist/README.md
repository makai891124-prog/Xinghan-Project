# 伽罗瓦扭转不对称与 `D4` 矩阵单元信用发散（条件归约 `T → C`）

公开研究附录 · 2026 年 12 月

研究台为 `bsd`，对应任务为 `L-bsd-sha-ops-p643-rebuild-theory`。命题陈述与上游依赖模块来自 [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs)（提交 `426769413ca2b7218db639d74c98062f9b6ebcce`，Apache License 2.0）。本目录原创归约证明与复核脚本按仓库根目录 [MIT License](../../../LICENSE) 提供，说明文档按 [CC BY 4.0](../../../LICENSE-DOCS.md) 提供。

**结论性质：条件归约（`T → C`）。** 本附录在 Lean 4.36.0 中完整证明了冻结命题之间的蕴含关系，不含 `sorry` 或自定义公理（仅依赖 `[propext, Classical.choice, Quot.sound]`）。它**不构成**对 `L-bsd-sha-ops-p643-rebuild-theory` 或 `BlockInitialTheoryFixed` 任一方的无条件证明或反驳，也不代表平台裁决。

## 冻结定义中的伽罗瓦扭转不对称

在冻结的上游模块中，存在两处对有限位 `v : FinPlace D.K` 是否施加伽罗瓦自同构 `br : Gal(D.K/Q)` 扭转的不一致：

- `ClosureShaAvImpossibleV1/I04OpFsAndFee.lean`（第 148–149 行）定义 `scriptBopIntegralAt` 时未对位置 `v` 施加 `br` 扭转；
- `ClosureShaOpsSweetspotV2/Defs.lean`（第 140–142 行）定义 `guardFixed` 时施加了伽罗瓦扭转 `scriptHere D u br`。

在星汉计划“观测与构造”的视角下，这等价于两套局部计费账本对“共轭位”采用了不同的换轴参照：一侧读取本位 `u2`，另一侧经过自同构 `σ` 映射到共轭位 `u1`。

## 已形式化定理

文件 [ImpliesNotInitialFixed.lean](ImpliesNotInitialFixed.lean) 证明了：

```lean
theorem blockRebuildTheoryFixed_imp_not_blockInitialTheoryFixed :
    Conjectures.Bsd.ShaOpsSweetspotV2.BlockRebuildTheoryFixed →
    ¬ Conjectures.Bsd.ShaInitialV2.Fixed.BlockInitialTheoryFixed
```

证明主线：

1. **构造 `D4` 移位门与 2×2 矩阵单元（第 1 节与第 4 节）**：在前 4 个比特 `{0, 1, 2, 3}` 上定义旋转 `gR`（`gR^4 = 1`）与反射 `gS`（`gS^2 = 1`，`gS * gR * gS = gR^3`），在群代数内构造
   - `zOp = 1 - gR^2`、`aOp = zOp * gS`、`bOp = zOp * (gR * gS)`；
   - `E11 = 2*zOp + 2*aOp`、`E22 = 2*zOp - 2*aOp`、`E21 = bOp * E11`、`Zp = 4*(1 + gR^2)`；
   满足 `E11^2 = 8*E11`、`E22^2 = 8*E22`、`E11*E22 = E22*E11 = 0`、`E21*E11 = 8*E21`、`E22*E21 = 8*E21`、`E21^2 = 0` 以及中心分解 `E11 + E22 + Zp = 8*1`。
2. **分裂无分歧素数上的共轭位分离**：取 `D = InvAux.DD`（数域 `D.K = CyclotomicField 4 Q ≅ Q(i)`，判别式无分歧），存在奇素数 `q > 5`（如 `13, 17, 29, 37`）满足 `q | (A^2 + 1)`。元素 `α_+ = A + i` 与 `α_- = A - i` 满足 `|α_+ - α_-|_q = |2i|_q = 1` 而 `|α_+ α_-|_q < 1`，故共轭复共轭 `σ(i) = -i` 交换两个等权（各 `1/2`）的有限位 `u1 ≠ u2`。
3. **中国剩余定理（CRT）零损耗族与信用发散**：在 `u1` 处构造由 `Bn` 加权的算子族 `T_n = Bn * E11 + (1 - Bn) * E21`。在磁带侧 `E21` 作用在 `X1 = range(E11)` 上产生零损耗（`deg [m_n] X1 = 0`），满足 `P.Fits ⊤`；但在槽位侧，未扭转的 `Plate.Full.enf_maps` 检查与带扭转的 `guardFixed` 发生错位，迫使 `u2` 处的信用 `P.credits (.ordinary s.val) n ≤ -2` 沿着超滤子最终成立，与 `fee_nonneg_fixed`（`0 ≤ len X1 * S'.fee f0`）矛盾。

## 文件与复核

- [ImpliesNotInitialFixed.lean](ImpliesNotInitialFixed.lean)：2,251 行（含头部许可说明共 2,265 行），无 `sorry`，无自定义公理。
- [Review.lean](Review.lean)：公理审计入口。
- [axioms.txt](axioms.txt)：Lean 4.36.0 全量编译（18,775 个构建任务）实测公理输出：
  `'Conjectures.Bsd.ShaOpsP643RebuildTheory.blockRebuildTheoryFixed_imp_not_blockInitialTheoryFixed' depends on axioms: [propext, Classical.choice, Quot.sound]`
- [check_d4_twist.py](check_d4_twist.py)：仅用 Python 3.10+ 标准库的精确有理数群代数复算脚本。

在仓库根目录复算代数恒等式与分裂素数机制：

```sh
python -X utf8 reductions/2026/bsd_galois_twist/check_d4_twist.py
```

在已配置 `goldbach-proofs`（提交 `426769413ca2b7218db639d74c98062f9b6ebcce`）及 Lean 4.36.0 的 `lean/` 工程内，将 `ImpliesNotInitialFixed.lean` 置于 `Conjectures/Bsd/ShaOpsP643RebuildTheory/ImpliesNotInitialFixed.lean` 后可执行：

```sh
lake build Conjectures.Bsd.ShaOpsP643RebuildTheory.ImpliesNotInitialFixed
lake env lean /path/to/Review.lean
```

（注：本机先前的 `lake build` 完整构建记录 18,775 个任务已确认 `[propext, Classical.choice, Quot.sound]`；单独加载全部 Mathlib 缓存 `.olean` 时受限于本机当前可用内存，如需重放建议预留充足内存。）
