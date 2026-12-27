# 两列邻点能否同时满足两种次序？

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [主文](two-halvings.md) · [六邻点](fan-order.md) · [两侧换根](reverse-roots.md) · [交互图第 07、08 页](two-halvings.html) · [Lean 入口](Lean/Study.lean) · [声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv)

**不能。三块反设下，BC 控制分量至少接触十四张面，计重。** 上一篇得到两处公共点换根。这里先从平面性推出两列外邻点逐位相补，再从同一端的十时刻记录推出相反方向的两个模六等差关系。两者在六格上矛盾。最后用面表的奇偶性排除十三。

先把两个容易混淆的量放在一起。

| 计数 | 怎样数 | 已证明的结论 |
|---|---|---|
| [原十二项问题](twelve-defect.md)中的 $L$ | 面中恰有一个指定分量点时，取一次对边 | 在原冻结、受阻条件下，十二项不能双向非零。[四处余位的校正项](exact-slots.md)另有精确计数 |
| [三块接触面](star-flux.md)中的 $T$ | 上述面加上恰有两个指定分量点的面 | 在本文条件下必为不少于十四的偶数 |

沿用有限平面五圈、有限支撑、固定边界、定向三角面表和邻点沿面连通。假设没有五邻点双重复用，同边界实现恰有三种 AD／BC 分组图，且控制位属于 BC。若控制位是 AD，本篇下界不适用。更一般地，有[两批实际十步](star-flux.md)且大块占一半就够了，见 [`fourteen_half`](Lean/ThirteenFanResult.lean#L53)。

## 一　两端都从 A 点读到 D 点

反设 $T=12$。[此前已证](fan-order.md)控制分量只有一条边 $uz$。把两个公共第三点记为 $y,e$，初色依次为 A、D。两列都从 $y$ 读到 $e$。

$$
\begin{array}{c|cccccc}
u&y&d&a&w&b&e\\
z&y&d'&a'&w'&b'&e\\
\text{初色}&A&D&A&D&A&D
\end{array}
$$

每列内六点不同。两列沿面表的有向次序相反，因为共边两侧的第三点要对应同一张面表的两种边向。**不假定两列除端点外互不相交。** 见 [`ordered_pair`](Lean/ThirteenFanJoint.lean#L52) 与 [`fixedSix`](Lean/ThirteenFanShape.lean#L56)。

记 $\sigma$ 使 $u,z$ 读 B、C，$\tau$ 只翻这一位。第一列在 $\sigma$ 中读第一帧，第二列在 $\tau$ 中读第一帧。以下“接根”指在删去原中心 $v$ 的图上经指定双色路接到五圈上相应的点。两根 $m,n$ 是 $p,s$ 的某种排序，使 $y$ 在 $\sigma$ 接 $m$，在 $\tau$ 接 $n$。

## 二　共路时如何用平面性

[`fan_cut`](Lean/ThirteenFanCut.lean#L37) 是一个只涉及图和路的引理。某中心连到 $a,w,b,d$，有边 $aw,wb,ad,be$，且 $a\ne b$。中心外有两块互斥的顶点集合。第一块内有路 $a\leadsto b$。第二块内有路 $w\leadsto d$，还有一条避开 $w$ 的路 $d\leadsto e$。这些条件一起违反平面性。

证明把后一条路收缩到 $d$。第一块的路全程保留。第二块的前一条路可能多次出入收缩集，到**第一次**进入时即可接到新端点。于是四个邻点排成一圈，两对相对点在中心外经互斥顶点集相通，给出禁止的 $K_5$ 子式。见 [`keep_road`](Lean/ThirteenFanCut.lean#L13) 和 [`hit_fold`](Lean/ThirteenFanCut.lean#L22)。同一块中的路无须简单，也无须两两分开。

### 同列的两个内部 A 点接不同的根

在 $\sigma$ 中，$a,b$ 不能都接 $m$，因为 [BD 必经点所需的两根](fan-order.md)必须同时在 $u$ 的 A 邻点中出现，而这些点只有 $y,a,b$。

若都接 $n$，第一块取 $\sigma$ 中 $n$ 的 AC 区。它避开 $u$，也避开 $z$，因为 $z$ 与 $y$ 相邻。第二块取第一块以外且去掉 $u$ 的点。它含 $\tau$ 中从 $w$ 到 $d$ 的 BD 路，两行只在 $u,z$ 处不同。它也含 $d,y,z,e$ 这段。以 $u$ 为中心，应用刚才的引理。故 $a,b$ 分属两根。见 [`no_double_root`](Lean/ThirteenFanObstruction.lean#L40) 和 [`other_two`](Lean/ThirteenFanOpposed.lean#L55)。另一列同理。

### 两列相同位置也要接不同的根

若 $a,a'$ 接同一根，交换两列及其对应的行后，可设 $a,a'$ 接 $m$，$b,b'$ 接 $n$。重新选取两个集合。

- 第一块包含原中心 $v$、点 $z$、$\sigma$ 的 $n$ 根 AC 区、$\tau$ 的 $m$ 根 AC 区。在**原图**中，它支持 $b\leadsto n\to v\to m\leadsto a'\to z$，且避开 $u$。见 [`long_way`](Lean/ThirteenFanAcross.lean#L40)。
- 第二块用第一块的补集再去掉 $u$。它支持 $w,a,d,y$，也支持从 $e$ 到 $w$ 的路。后者从 $e$ 到 $b'$，沿 $\tau$ 中接到 $u$ 的 AC 路在首次进入 $u$ 前停下。前缀避开 $u$，也避开当行读 B 的 $z$，故可原样移到 $\sigma$。前缀各点在 $\sigma$ 接 $m$，在 $\tau$ 接 $n$。最后一个点是 $y$ 或 $a$，不可能是 $b$。从这里接到 $a$ 再到 $w$。见 [`before_u`](Lean/ThirteenFanAcross.lean#L57) 和 [`short_way`](Lean/ThirteenFanSkew.lean#L50)。

这时用 $u$ 为中心、$b,e,z$ 为三条连续辐条，另一段为 $w,a,d,y$，再用一次 [`fan_cut`](Lean/ThirteenFanCut.lean#L37)。得到 [`no_skew`](Lean/ThirteenFanSkew.lean#L73)，于是 $a,a'$ 接不同根，$b,b'$ 也接不同根。见 [`fan_match`](Lean/ThirteenFanMatch.lean#L44)。

## 三　同一列如何同时读到第一帧与第七帧

第一帧在 $y,a,b$ 读 A 或 D。把[倒退一步的同一底图](reverse-roots.md)重新命名，六点从 $e$ 向 $y$ 反读，同一空间论证又给出 $e,w,d$ 的两根分配。它们在第七帧读 A 或 B。两次读数的行号如下。

| 位置 | 第一列 | 第二列 |
|---|---|---|
| $y,a,b$ | 从 $\sigma$ 出发 | 从 $\tau$ 出发 |
| $e,w,d$ | 经小块 $Q$ **返回 $\tau$** 的实际轨迹 | 经小块 $R$ **返回 $\sigma$** 的实际轨迹 |

没有把第一列下行的出发者指定为 $\sigma$，也没有把第二列下行的出发者指定为 $\tau$。返回行决定倒退一次后的着色。取等时，同一批的边值对其中的每条轨迹都给出相同的读数限制，因此可以合用。见 [`read_first_three`](Lean/ThirteenFanRead.lean#L56)、[`rev_six`](Lean/ThirteenFanMirror.lean#L62)、[`read_last_three`](Lean/ThirteenFanLast.lean#L58) 和 [`combine_read`](Lean/ThirteenFanCombine.lean#L43)。

下文以同一个字母表示对应位置读到 A 的 0 或 1 指标。于是同列 $a+b=d+w=1$，另一列同理。两列的每个对应位置也都相加为一，包括 $y,e$。同点在不同行的指标可以不同。

## 四　六格矛盾

取沿面表正向的列为第一列，必要时同时交换相应的行号。由[接触面的取等](star-flux.md)，六个边值的余数分别为

$$
n+2i,\qquad m-2i\pmod 6,\qquad i=0,\ldots,5.
$$

这里重新用 $n,m$ 表示整数首值，二者均为偶数。参见 [`progress_forward`](Lean/ThirteenFanProgress.lean#L51)、[`progress_back`](Lean/ThirteenFanProgress.lean#L66)。只保留以下蕴含，空格暂不限定。见 [`read_a`](Lean/ThirteenFanSignals.lean#L57) 和 [`read_d`](Lean/ThirteenFanSignals.lean#L74)。

| 外点初色 | 余数 0 | 余数 2 | 余数 4 |
|---|---|---|---|
| A |  | 1 | 0 |
| D | 1 |  | 0 |

由每列内部的两条和式和上表，

$$
2(a+d)=n\bmod6,\qquad a'+d'=1.
$$

例如正向列的 $a$ 位和 $b$ 位余数是 $n+4,n+8$。当一处留空时，另一处给出它的补数。$d,w$ 同理。精确的整数推导见 [`SixRead.forward`](Lean/ThirteenFanArithmetic.lean#L40) 和 [`SixRead.backward`](Lean/ThirteenFanArithmetic.lean#L47)。

逐位互补要求 $a+d=1$，所以 $n\equiv2$。正向列的余数依次为 $2,4,0,2,4,0$。这迫使 $y=e=a=1$，故 $y'=e'=a'=0$。但 $y'=0$ 排除 $m\equiv2$，$e'=0$ 排除 $m\equiv4$。于是 $m\equiv0$，此时 $a'$ 的余数为 $m-4\equiv2$，必读到 1。矛盾。

这一步只用了六格中四对位置的跨列互补。见 [`SixRead.center`](Lean/ThirteenFanArithmetic.lean#L53)、[`SixRead.not_both`](Lean/ThirteenFanArithmetic.lean#L60)、[`six_read_impossible`](Lean/ThirteenFanArithmetic.lean#L66)。从图上假设到矛盾的入口是 [`not_twelve`](Lean/ThirteenFanFinish.lean#L84)。

## 五　再排除十三

另给每条有向边一个反对称整数值。在控制分量内用两端的 B 指标之差。从控制点到外点用外点的 A 指标，反向取负，其他边取零。面中只有一个控制点时，两个外点恰为 A、D，面和为 $\pm1$。有两个控制点时，二者为 B、C，通往同一外点的两项相消，面和仍为 $\pm1$。其余面为零。控制分量不碰外圈，故全表面和为零。正负一样多，$T$ 为偶数。此步无需邻点沿面连通。见 [`parityEdge`](Lean/ThirteenFanParity.lean#L46) 和 [`star_even`](Lean/ThirteenFanEven.lean#L58)。

结合先前 $T\ge12$，得到 [`fourteen`](Lean/ThirteenFanResult.lean#L44)。三块反设的完整分支见 [`three_fourteen`](Lean/ThirteenFanResult.lean#L85)。作为一个直接推论，若三块中每个满足 [返回条件](Lean/ThirteenFork.lean#L25) 的候选控制位都属于 BC 且接触面数小于十四，就有五邻点双重复用，见 [`shortControls`](Lean/ThirteenFanResult.lean#L93) 和 [`short_double`](Lean/ThirteenFanResult.lean#L105)。

**范围。** 仍须处理 AD 控制位、较长的 BC 分量以及更多分组图。一般四色证明未完成。探索时试算过局部时间记录及少数余数组合。正式证明使用路径收缩、局部析取与整数算术，不读入地图分类库或试算结果。[交互图](two-halvings.html)只演示反设的必要条件。[复核步骤](README.md)。
