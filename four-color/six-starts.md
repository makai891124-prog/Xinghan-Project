# 六次起读，为什么只剩相隔三步？

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [连续三席](three-seats.md) · [前两个间距](two-windows.md) · [相隔三步](three-gap.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

对于同一条逐步换色轨道，记第 $i$ 帧的整张 AD／BC 分组为 $M_i$，并记

$$
R_i \iff M_i=M_{i+10}.
$$

等式逐点核对有限支撑，所有帧使用同一张删中心图。固定平面五轮、一张有向三角面表和一份边界读数为 A B A C D 的合法着色。反设没有双重复用。那么

$$
R_i,\ R_j,\ i<j\le i+5\ \Longrightarrow\ j=i+3.
$$

这就是 [`spacing`](Lean/ThirteenTranslateResult.lean#L57)。任意六个连续起点至多两个能回返。它不保证间距三一定可达。上次的[三个起点结论](two-windows.md)已处理间距一、二。以下分别补齐四和五。

## 一　恢复分组能恢复哪部分路径

一次真实换色先以当前第一席为根，重算 AC 连通分量，交换其中的 A 和 C，随后对齐色名。记对齐后的两次读数为 $X_t,X_{t+1}$。有两个局部事实。

* $X_t$ 属于 AC，恰好在 $X_{t+1}$ 属于 AD 时成立。
* 顶点属于这次交换的根分量，恰好在两帧读为 AA 或 CD 时成立。

见 [`pair_ac`](Lean/ThirteenRootClockMark.lean#L60)、[`marked`](Lean/ThirteenRootClockMark.lean#L43)。现在让两份实现走同一步，已知下一帧分组相同。于是上一步 AC 顶点集合相同。取第一份从根出发的任意 AC 路，第二份可以沿相同顶点原样走。根的颜色固定，沿路只能交替，所以路径上的**每个顶点在两份实现中的颜色都相同**。对调两份实现得到反向包含。见 [`common`](Lean/ThirteenRootClockPath.lean#L46)、[`inherited`](Lean/ThirteenRootClockPath.lean#L68)。

所以 $M_4=M_{14}$ 恢复了 $3\to4$ 与 $13\to14$ 的同一根区，也恢复了该区内换色后的朝向。这项推理并没有恢复其余 AC 分量的朝向。

## 二　相隔四步的整数边权

给每个点写下十七项真假值

$$
C_0,\ B_0,\ D_0,\ D_1,\ \ldots,\ D_{14}.
$$

从第 $t$ 项起的三个连续值依次检测该帧的 C、B、D，三项全假即为 A。相邻点在同一个读数上不能撞色。除了这些逐帧约束，再写入 $R_0,R_4$ 和上一节的根区信息，得到[点与边的条件](Lean/ThirteenOffsetTape.lean)。

边权只读第 0、4、8 帧。下表每个三位词依次限制这三帧，星号放开一帧，括号列出允许的颜色。每格取并集。若一条有向边的两端分别命中同一行的左右两格，记 $P(x,y)$ 为真。多次命中仍只算一次。

| 行 | 起点 | 终点 |
|---|---|---|
| 1 | B D ＊，(ABD) C C，A B B，(AC) A A | D B B，C D ＊，(BD) A ＊，＊ C A |
| 2 | C B ＊，B C D，(ABC) (AD) (ABC) | D (ACD) A，A B B |
| 3 | B D ＊，＊ C C，＊ A D | D B B，A D A，＊ A C |
| 4 | D B A，D ＊ C，B (ACD) A，A (ABD) B | C C ＊，B B ＊，B A (BCD) |

取 $W(x,y)=[P(x,y)]-[P(y,x)]$。在任一三角形上，若 $P(x,y)$ 为真，$P(x,z)$ 与 $P(z,y)$ 恰有一个为真。对循环次序和反向次序同时使用这条延续律，得到有向和为零。见[公式](Lean/ThirteenOffsetArrow.lean)、[`follow`](Lean/ThirteenOffsetFollow.lean#L11) 和 [`curl`](Lean/ThirteenOffsetCurl.lean#L32)。五圈外边依次为 $0,1,0,1,0$，总和为 2，与内边成对抵消矛盾。见 [`outside`](Lean/ThirteenRootClockRim.lean#L49) 和 [`gap_four`](Lean/ThirteenRootClockResult.lean#L71)。

## 三　间距五需要先核对两套时钟

[十五步证明](fifteen.md)在轮末还原色名。当前逐帧读法每步都还原，且只改动支撑内的颜色。若两种读法在某一帧仅相差一个色名置换，根路径逐边对应，交换与置换可交换。由 [`lift_link`](Lean/ThirteenTranslateLink.lean#L57)、[`move_comm`](Lean/ThirteenTranslateLink.lean#L63) 和 [`all_frames`](Lean/ThirteenTranslateLap.lean#L43) 归纳得到这种关系保持。轮末两种读法在支撑外也都保留原背景，因此五步变换相同，见 [`send_lap`](Lean/ThirteenTranslateLap.lean#L52)。

于是相隔五步的 $R_i,R_{i+5}$ 正好触发旧证明中的相邻两次回返矛盾。见 [`bounce_iff`](Lean/ThirteenTranslateBounce.lean#L48)、[`gap_five`](Lean/ThirteenTranslateResult.lean#L49)。

## 四　局部计算的范围

这里的边权是用计算探索局部布尔记录、线性方程及符号压缩后找到的。正式证明对任意顶点、边和三角形使用同一组谓词，用 Lean 的命题推理验证局部析取，整数推理完成求和。没有调用平面图构形分类表。它也没有宣称发现公式的全过程脱离计算。

下一步的[三步错位](three-gap.md)允许一张面上的整数和非零。要追问的是这一张面在其他实现中还能做什么。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
