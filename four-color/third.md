# 同一条边上的四列读数，能把五步出口提高到多少？

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [主文](two-halvings.md) · [十二项](twelve-defect.md) · [同位](same-bit.md) · [前一版定量估计](quarter.md) · [Lean 入口](Lean/Study.lean)

> 从甲块过去的每个顶点都有机会显示它的每一种颜色。回来的一行也许只用很少几个值。它们仍然要在同一批三角面上走通吗？

**必须走通。恰是这一点让四分之一的等号消失。** 以下保留项目的平面五圈、有限支撑、固定五点 $A,B,A,C,D$ 和支撑外取值，以及有向三角面条件。按各顶点属于 AD 或 BC 的整张图样分块。对全部合法起点，沿项目指定的五步过程数提前出口，含第零次检查。

| 实际块数与大小 | 有五步出口的起点占全部的比例，已证下界 |
|---|---|
| 只有一块 | 全部 |
| 两块等大 | $1/2$ |
| 两块大小比为 $2:1$ | $1/3$ |
| 两块大小比至少 $4:1$ | $3/5$ |

因块大小均为二的幂，这已覆盖至多两块的情形。**统一下界为三分之一。** 表中没有声称各下界都可达到。没有假设所有行都能走满十步。见 [单块](Lean/ThirteenQuarter.lean#L62)、[`Panel.two_rates`](Lean/ThirteenThird.lean#L33) 和 [`Setup.surface_third`](Lean/ThirteenThird.lean#L62)。最后一条构造无重复的全表 $S$ 和出口表 $T$，证明 $T$ 恰收录所有提前退出者，每行都有包含双重复用结论的见证，$|S|\le 3|T|$。

## 一　只接上确实存在的两段

先允许其他块存在。记 $P,Q$ 的大小为 $m,n$。令 $s$ 为从 $P$ 出发、前五次都受阻、第五步后经对齐落到 $Q$ 的行数。反方向同样计为 $t$。边界和支撑外固定。两方向各自是单射，所以

$$
s,t\le\min(m,n).
$$

在一个顶点 $u$，只看这两批行，留下四个集合。每列只收录这个位置在该列里真正出现过的颜色。

| 块 | 出发列 | 到达列 |
|---|---|---|
| $P$ | 赴 $Q$ 的 $s$ 行 | 从 $Q$ 来的 $t$ 行 |
| $Q$ | 赴 $P$ 的 $t$ 行 | 从 $P$ 来的 $s$ 行 |

同块在 AD 上把 A、D 记为低、高，在 BC 上把 B、C 记为低、高。到达列按[同位推导](same-bit.md)中 $r$ 所在侧的规则换标。一个顶点在不同面上重现时，四列都保持不变。对某列说“逐点覆盖”，指每个位置的每种可能取值都在那一列出现过，位置不同可以由不同行见证。

**同时包含不可能。** 若两向非空，校正后不能处处有

$$
P_{\rm 出}\supseteq P_{\rm 到},\qquad Q_{\rm 到}\supseteq Q_{\rm 出}.
$$

这里比较的是同一顶点的两列。证明使用 [四列定义](Lean/ThirteenPorts.lean)、[`Panel.pass_triangle`](Lean/ThirteenFourColumns.lean#L75) 和 [`Panel.no_domination`](Lean/ThirteenDirection.lean#L60)。只要 $P$ 的出发列与 $Q$ 的到达列都逐点覆盖，两个包含关系就自动成立，故 $t=0$。见 [`Panel.no_full_arrow`](Lean/ThirteenDirection.lean#L70)。从 $Q$ 回来的哪怕只有一行也足以触发矛盾。

## 二　包含关系如何沿三角面传播

在每个块上沿用[同位推导中的窗口](Lean/ThirteenWindow.lean)。每个窗口有六个命题，分别记录分组、侧别、出发列的低与高、校正后到达列的低与高。把 $P,Q$ 的窗口并列。下表中每个二字码，首字读 $P$，次字读 $Q$。字母只是命题的缩写，允许一个位置满足多个条件。与同位推导的表对照时，本表用 U、V 表示 `inA`、`inD`。

| 写法 | A | B | C | D | a | d | X | Y | U | V |
|---|---|---|---|---|---|---|---|---|---|---|
| `Window` 中的谓词 | la | lb | lc | ld | ra | rd | outA | outD | inA | inD |

定义有向标记 $M(u,v)$。只要某一行的左右条件分别在 $u,v$ 成立，标记即为真。每格内取“或”，两格间取“且”。源代码为 [`Passage.mark`](Lean/ThirteenPassage.lean#L57)。

| $u$ 的条件 | $v$ 的条件 |
|---|---|
| `dX dY da dd` | `AC` |
| `Ad DD` | `AA dd` |
| `aA dC` | `BD` |
| `BC CA UB dA dC` | `VD` |
| `BC aC dB` | `aA aD` |
| `dA dD` | `UC Ud VB Vd` |
| `CB` | `AA AX Aa BD DC` |
| `AC CB` | `Da` |
| `AX Aa CY Cd dC dX dY da dd` | `DB` |
| `BD CA` | `Bd Ud Vd aD ad dd` |
| `CC` | `AB BA DD Da VD aD` |
| `BY Cd` | `AX Dd` |
| `BY CX` | `AB Ad DC Dd` |
| `dA` | `dB dd` |
| `Bd Ca` | `AB Aa DC Da` |
| `UB VC aC dB` | `BA CD` |
| `BC` | `AA CD DB` |

在同一张三角面 $u,v,w$ 上，若 $M(u,v)$ 为真，$M(u,w)$ 与 $M(w,v)$ 恰有一个为真，另三个反向标记均为假。见 [`Passage.advance`](Lean/ThirteenContinueBoth.lean#L26)。于是

$$
\omega(u,v)=[M(u,v)]-[M(v,u)],\qquad
\omega(u,v)+\omega(v,w)+\omega(w,u)=0.
$$

三边均无标记时同样成立。按有向面求和，内部边反向抵消。外面五点直接代入却得到 $2$。见 [`Passage.flat_index`](Lean/ThirteenDirection.lean#L29) 和 [`Panel.amount_rim`](Lean/ThirteenPassageRim.lean#L43)。

这个边权的寻找用过局部试算。证明把它明写为十七组直积，展开有九十六个端点配对，用 Lean 的命题化简和分支推理检查传播。证明不调用优化器、不枚举地图，不读取外部构型分类结果。若要求连有限的局部逻辑分支都不用，这段仍有化简的空间。

## 三　为何最小的保证落在二比一

在一个块里，若某点可取两值，翻动对应自由分量把两值一一配对。因此严格过半的行就逐点覆盖。若 $2s>\max(m,n)$，赴 $Q$ 的这批行在两端都严格过半，只能 $t=0$。互换也成立。见 [`Panel.one_way`](Lean/ThirteenDirection.lean#L81)。

现在才要求恰有这两块。五次都受阻就必须换块，故提前出口总数为 $E=m+n-s-t$。设 $m\ge n$。

* 若 $m=n$，单向时 $s+t\le m$。双向时 $2s,2t\le m$，相加仍得 $s+t\le m$。
* 若 $m=2n$，两次单射给 $E\ge m-n=n$。
* 若 $m\ge4n$，同一估计给 $5E\ge3(m+n)$。

可核查 [比例与进位](Lean/ThirteenRatios.lean) 和 [`Panel.quarter_never`](Lean/ThirteenThird.lean#L47)。这里的 $E$ 数起点，一个起点无论能找到几个出口都只计一次。

## 四　若三分之一取等

必须 $m=2n$、$s=t=n$。小块全部受阻，且它的到达列与出发列都完整。大块有一半提前退出。由 [`Panel.common_slice`](Lean/ThirteenBothMajorities.lean#L36)，大块必有同一个顶点上的同一个自由分量 $j$，其出发列和到达列分别固定在 $b,d$。由于两列都恰占半数，用单射再数一次，每列都占满指定的那一半。

$$
\sigma\text{ 赴 } Q\iff\sigma_j=b,\qquad
\sigma\text{ 从 } Q\text{ 到达}\iff\sigma_j=d,\qquad
\sigma\text{ 提前退出}\iff\sigma_j=1-b.
$$

仅当这个分量在 $r$ 侧且属于 AD 时，$b=d$。于是从大块任一受阻行出发，五步到小块，再五步回大块。若 $b\ne d$，返回时已进入提前退出的那半块。若 $b=d$，返回时仍在可继续的那半块。两种条件都尚未据此构造出真实取等的图。

大块出口指示函数的未归一化带符号响应仅有常数项和第 $j$ 个单坐标项非零，绝对值均为 $n$。参见 [`Panel.one_third`](Lean/ThirteenSliceFill.lean#L47) 和[谱的推导](quarter.md)。这也解释了为何不能把两个方向各自失去的半块，当成两个独立的自由参数。

本篇没有处理所有三块或更多块的情形，也未从任意平面图自动构造研究所用的有向三角面输入。一般四色证明仍未完成。
