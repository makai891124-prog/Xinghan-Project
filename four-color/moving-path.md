# 同一张有限的图，每次有路，却没有一条路每次都在

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [打开交互图](moving-path.html) · [切断判据](silent-cut.md) · [交叠表](four-root-current.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

这回答开头一个具体的疑问。旧的阻挡路消失以后，新路必须在同一张有限的真实图上出现。能否仅凭这点，断言改道不能一直重复？

**只要允许重复同一状态，改道可以一直重复。** 下面两份实现可以来回交换。它们共用顶点、边、面、五圈颜色和所有顶点的第一位，且没有一条 $BD$ 路能在两份实现中通用。这个互换还没有被要求遵守项目的十步回返规则。不能把它当成那个动力系统的周期反例。

## 一　图和三份着色

在圈 $P,Q,R,S,T$ 内放入 $U,I,V,W$。按同一个循环方向取十一张面

$$
PQU,\ QRS,\ QSU,\ USI,\ IST,\ PUV,\ UWV,\ UIW,\ ITW,\ TVW,\ TPV.
$$

把五圈另一侧的中心叫作 $O$，只连五个圈点。所有边在 [Lean 的边表](Lean/FourteenExchangeDiskModel.lean)中明确给出。可先[打开图](moving-path.html)，点 $V$ 或 $W$ 交换记录。

| 实现 | P | Q | R | S | T | U | I | V | W | O |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 甲 | A | B | A | C | D | D | A | B | C | 空 |
| 乙 | A | B | A | C | D | D | A | C | B | 空 |
| 丙 | C | B | A | C | A | A | B | B | C | D |

甲、乙在删点图上合法，丙在全图合法，见 [`start_good`](Lean/FourteenExchangeDiskModel.lean#L82)、[`finished`](Lean/FourteenExchangeDiskModel.lean#L87) 和 [`exit`](Lean/FourteenExchangeDiskModel.lean#L91)。单图验证逐边检查三份给定的赋值，后面的全称结论通过推导获得。

## 二　只交换一次，就能把两句话分开

$V,W$ 构成一个自由的 $BC$ 分量，接触 $P,U,I,T$ 所在的 $AD$ 分量。固定第一位和原圈颜色，$U$ 必须取 $D$，$I$ 只能取 $A$，$V,W$ 只能在 $B,C$ 之间互换。见 [`frozen`](Lean/FourteenExchangeDiskResult.lean#L33)、[`exact_pair`](Lean/FourteenExchangeDiskResult.lean#L41)。两种读法分别给出

$$
Q\to U\to V\to T,\qquad Q\to U\to W\to T .
$$

两次都能用作 $BD$ 路径的顶点只有 $Q,U,T$。图中没有 $UT$ 边。$T$ 在公共范围内孤立，允许折返也无济于事。见 [`no_common`](Lean/FourteenExchangeDiskResult.lean#L28)。交换后的六张变号面正是上表面列中的后六张。

按[前篇的割](silent-cut.md)看，取 $H=\{Q,U\}$。$UV$ 与 $UW$ 同在割上，同在一对簇之间，甲中分别为 $DB$ 和 $DC$，一个要求开，一个要求关。切断这一个割的尝试因此失败。

## 三　把第一位也放开

只保持 $A,B,A,C,D$ 这份五圈读数。$Q,S$ 之间直接有 $BC$ 边。$U$ 与 $P,Q,S$ 相邻，所以只能取 $D$。$I,V,W$ 都与 $U,T$ 相邻。若三者都不取 $B$，就只剩 $A,C$。$I$ 邻接 $S$ 只能取 $A$，$V$ 邻接 $P$ 只能取 $C$。$W$ 同时邻接二者，无色可取。因此三者至少有一个为 $B$，总能用它把 $U,T$ 接通。

见 [`forced_d`](Lean/FourteenExchangeDiskMandatory.lean#L34)、[`middle`](Lean/FourteenExchangeDiskMandatory.lean#L42) 和 [`both`](Lean/FourteenExchangeDiskMandatory.lean#L57)。合并后得到 [`order_of_choices`](Lean/FourteenExchangeDiskResult.lean#L67)，其中 $\mathcal G$ 是固定原边界的全部合法内部实现。

$$
\forall g\in\mathcal G\ \exists \pi\;\mathrm{BD}(g,\pi),
\qquad
\neg\exists \pi\ \forall g\in\mathcal G\;\mathrm{BD}(g,\pi).
$$

丙说明全图仍然有四色着色。局部阻挡的普遍性止于这份边界。

## 四　读回四个根

甲、乙的[有向路](strip-current.md)依次为 $Q,S,U,W,T$ 与 $Q,S,U,I,T$。符号流经过的顶点会变。两次 $QS$ 上的两个第三点却都是 $U,R$，恰好给出[四根交叠](four-root-current.md)中的正单位。这里按图直接读出，不要求所有图都共用同一条贡献边。

这是一张带 $QS$ 弦的小盘。Lean 在本例中证明列明的抽象图上的合法着色、固定边界的全称结论和不存在公共路。平面画法由面表与交互图展示。没有把它假设成临界反例，没有以此宣称最小性，也未要求它满足同表场景里的所有起点条件。

[在同一张图上直接改第一位](change-field.md)

[只固定五圈与固定逐面整数和的差别](nine-signs.md) · [选面交互图](two-units.html)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
