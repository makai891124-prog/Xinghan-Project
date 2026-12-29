# 同一批代表如何应付所有后续线性问题

[入门](branch.md) · [核验](branch-checks.md) · [声明索引](../checks/proofs.tsv)

## 问题的范围

给定有限三端口表 $G$，取 $K=\mathbb F_4$，用 $P=\mathbb Z/3$ 表示非零域元的指数。记 $\chi(i)=\omega^i$。点标记 $d_e\in P$ 以 $0,1,2$ 为非负整数费用，不同边的费用相加。重复多出三个点对当前读数没有帮助。

$$Z_G(d)=\sum_{c\in P^E}\prod_{v=(x,y,z)}[\chi(c_x)+\chi(c_y)+\chi(c_z)=0]\prod_{e\in E}\chi(d_e c_e).$$

这里 $E$ 是表中出现的边名去重后的列表。$Z_G$ 对应 [`score`](../Lean/FifteenEnergy.lean)。使用形变参数 $(0,0,1)$，不对一般泡沫或其未形变次数作外推。[`marked_iff`](../Lean/FifteenNet.lean) 已证明存在非零读数与存在合法赋值等价。[`Z_bit`](../Lean/FifteenControl.lean) 给出值域。

## 代表引理

元组 $e$ 带有原始标签、自然数费用和行 $r_e:C\to K$。在有限列清单中可找到所有列的代表，允许漏掉整列全零的列。列顺序任意。每到一列 $x$，若该列为零便跳过。否则选出该列非零的最便宜行 $p$，记下其原始标签，令

$$r'_e(y)=r_e(y)+r_e(x)r_p(x)^{-1}r_p(y).$$

费用和标签不动。域的特征是二，所以这一列变为零。原本相同的列依然相同。主元行本身也成为零行。

**不变式**　对任一线性泛函 $f$ 和任一满足 $f(r_e)\ne0$ 的行，输出标签中都有一个原始行 $b$ 满足 $f(r_b)\ne0$ 且 $w_b\le w_e$。选标签的过程与 $f$ 无关。这里的全称量词在前，同一份保留列表可以服务不同的后来者。

按剩余列数归纳。没有剩余列时所有行是零，条件不成立。若主元不更贵且有非零读数，直接取它。其余情形有两种理由保证费用不超过 $w_e$ 的全部行在消元前后的读数相等。

- 若 $f(r_p)=0$，由线性得到相等。
- 若 $w_p>w_e$，任何不更贵的行在 $x$ 上都为零，否则主元选择违反最小性。

因此归纳假设可以应用于变换后的 $e$，并把所得标签提升回变换前的行。这两次经过同一费用门槛。整个论证无需统计有多少种合法着色。

[`pivot_spec`](../Lean/FifteenBranchPivot.lean)　[`clear、small、origin`](../Lean/FifteenBranchReduce.lean)　[`record、preserve`](../Lean/FifteenBranchPreserve.lean)

## 落回同一张图

门操作逐点乘入一个顶点的指示函数。封边操作固定这一条边的点数 $i$，按它的三个指数取值计算

$$T_i(u,v,w)=u+\omega^i v+\omega^{-i}w.$$

从常数行一开始，依次读入每个顶点，在边的最后一次出现后封边。封掉的变量在所有剩余门里都不再出现，故可把三项和与后部求和交换。`exact_score` 证明最后在 `bare` 处读到的恰是 $Z_G$。这一步用到了边名一致和封边时机。若两端被当成两个独立变量则结论改变。

在处理前缀 $p$ 后，记所得行为 $R_p(d)$。`locality` 证明它只看已出现但没封的边，记集合为 $F_p$。因此列可以取这 $k$ 个变量的 $3^k$ 种赋值。这里的时间只编码处理次序。

[`schedule`](../Lean/FifteenBranchSchedule.lean)　[`future、chain`](../Lean/FifteenBranchLinear.lean)　[`unpack、exact_score`](../Lean/FifteenBranchScore.lean)　[`locality、width_bound`](../Lean/FifteenBranchFront.lean)

## 分支与合并

要求一个点表集合 $D_p$ 对所有 $d,f$ 满足

$$f(R_p(d))\ne0\Rightarrow \exists b\in D_p,\quad w_p(b)\le w_p(d),\quad f(R_p(b))\ne0.$$

费用只计算已封的边。空前缀取一个空标记。增添一步操作 $A$ 时，先将目标问题拉回为 $f\circ A$。门操作没有新选项。封边时用目标标记在新边上的选择拉回，归纳后把同一选择写入替代标记。旧边没有被改动，双方费用增加相等。把所有这种分支保留，再用代表引理筛掉冗余行，就得到下一份 $D$。

末尾取 $f(r)=r(\mathrm{bare})$，选最便宜的非零行。若存在一个更便宜的全局标记，就会在最终列表中产生一个不更贵的回答者，矛盾。若没有非零行，任何标记的读数都为零。具体三端口表的证明没有使用平面性或度数以外的几何结构。

[`Enough、to_right`](../Lean/FifteenBranchRetain.lean)　[`merge、through_all`](../Lean/FifteenBranchExpand.lean)　[`cheapest、fail、solves_exactly`](../Lean/FifteenBranchSearch.lean)

## 经证明的实现

参考实现以原始点表重算每行。`fast` 用三叉树显式存储当前截面的全部单元格。每一步对原始行做局部更新，再在临时副本中消元。标签同时携带未消元的原始行和对应的点表。`agrees` 证明两种实现的返回值相等，涵盖平手选择和空结果。

[`prune_name`](../Lean/FifteenBranchTag.lean)　[`exact_cache、sub_eq`](../Lean/FifteenBranchCache.lean)　[`exact_compress、exact_trim`](../Lean/FifteenBranchPrune.lean)　[`advance_eq`](../Lean/FifteenBranchAdvance.lean)　[`agrees、optimal、all_zero、fast_iff`](../Lean/FifteenBranchFast.lean)

这里的上界只针对一次筛选后的标签数。它不等于总内存、临时消元空间或运行时间。宽度增长时仍可能指数增长。也没有声称每个任意线性泛函都可由平面后半图实现。证明只需要反向包含。
