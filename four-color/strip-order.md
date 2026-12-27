# 两列邻点共用首尾，四套配对会选中同一位置吗？

**后续进展**　[两端的邻边净次数](integer-shore.md)已从任一净次数非零的邻边构造出两列，并证明对应净次数互为相反数。

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [第十三次总览](two-halvings.md) · [四套配对的来源](cross-forest.md) · [六格情形](fan-contradiction.md) · [Lean 入口](Lean/Study.lean) · [声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv)

**会。** 设两份实现只交换相邻两点 $u,z$ 的 B、C。沿 $u$ 的外邻点取一列，沿 $z$ 的外邻点再取一列。两列的起点是同一个物理点，终点也是同一个物理点。每列内部不重复，沿实际边相接，初色 A、D 交替。沿用[前篇](cross-forest.md)中大块逐行取等的条件。

- **两列必定等长。** 不用预先给出长度，也不用假设两列内部互不相遇。
- **同一位置的两点，在两套不同的双色层中都配在一起。** 对 A 点用 AB、AC。对 D 点用 DC、BD。其中 AC 暂时接合两根，在原图中至多一对需要分开接根。
- 若有一对 A 点确实需要分开，两列中每个对应 A 点的第一帧读数都互补。这适用于原图中任意满足上述条件的两列，无须这对特殊点也在列中。

在实际的两批十步回返中，若控制分量只含这一条边，还能对第一帧、第七帧分别指出一个至多出现一次的现象，并在两列之间逐位传递。详细量词见第四节。

## 一　为什么合并、折返不会破坏这次传递

先只用平面性和配对。固定边 $uz$。左列每点都接 $u$，右列每点都接 $z$。去掉 $u,z$，在两个互斥顶点集合中分别走路。左、右列的点对其中一层有资格，沿列每一步都换层。每层的每个有关连通分量恰有一个左点和一个右点。两点允许重合。这个条件用 [`Bands`](Lean/ThirteenOrderBands.lean#L20) 表示。

设已经配好 $a,b$，在两列上分别走一步到 $c,d$。记 $K$ 为配好 $a,b$ 的整块连通分量。

> 若 $c$ 到 $d$ 有一条避开 $u,z,K$ 的路，则它们在另一层配对。

假设不配。则 $c,d$ 各自所属的另一层分量不同。加上 $K$，一共有三个互不相交的连通集合，每个都接到 $u,z$。先在第一块内把一条 $a$ 到 $b$ 的路收成一点。原来的边 $ac,bd$ 分别从这一点接向其余两块。那条绕行路避开了第一块，故仍可用。

接着从 $c$ 出发，沿它通往右边配对点的路收缩。绕行路可能多次进出收缩集。沿绕行路归纳，若前一点已收在根中，就用从根伸出的边继续。若还在外面，原边保留。对 $d$ 从另一端做一次相同的事。现在 $u,z$ 有三个公共邻点，第一点到其余两点都有边，余下两点之间也有路避开第一点和 $u,z$。这正违反了前篇的 [三路分离](Lean/ThirteenCrossThree.lean#L18)。

[`outside_walk`](Lean/ThirteenOrderOverlap.lean#L20) 处理全程避开，[`from_fold`](Lean/ThirteenOrderOverlap.lean#L27) 处理反复进出，[`two_followers`](Lean/ThirteenOrderFollow.lean#L18) 与 [`next_pair`](Lean/ThirteenOrderNext.lean#L20) 完成收缩。这里用到的互斥来自颜色和连通分量。绕行路与后两个分量怎样交叠都允许。

## 二　怎样从相同首尾推出相同次序

第一对是同一个点，长度零的路已经把它配好。现在假设第 $i$ 对已经配好。把两列剩下的部分在末端接起来，得到一条从左列下一点到右列下一点的路。

它能否回到刚才那一块 $K$？左列若有后续点落在其中，就会在 $K$ 里找到两个不同的左点。右列同理。所以余下两段即使互有交叠，都避开了 $K$。由第一节，下一对必配。若一列先走完，其末点既然是公共点，就只能配自己。另一列再走到这个末点会在自身内部重复。因此两列同时走完。

[`Bands.skip`](Lean/ThirteenOrderStrip.lean#L43)、[`Bands.meet`](Lean/ThirteenOrderStrip.lean#L58) 给出绕行路，[`Bands.not_short`](Lean/ThirteenOrderAlign.lean#L35) 排除先走完，[`Bands.align_shared`](Lean/ThirteenOrderAlign.lean#L61) 给出逐位关系。[`Parallel.length`](Lean/ThirteenOrderParallel.lean#L22)、[`Parallel.pos`](Lean/ThirteenOrderParallel.lean#L41) 分别取出长度和任意位置的陈述。

把这个论证应用两次。

| 配对系统 | A 位置用的路 | D 位置用的路 |
|---|---|---|
| 第一套 | AB | DC |
| 第二套 | AC，临时连接 $p,s$ | BD |

同一行的两层顶点集不交。两套系统之间允许交叠。两套都在加边图中使用，它是原图沿轮辐收缩、再删边的子式，见 [`tie_minor`](Lean/ThirteenOrderTie.lean#L28)。新增边一端 A，另一端 C。除了 AC，其他三层走不到这条边的两端，故结论还原在删中心图中。合起来得到 [`outer_bands`](Lean/ThirteenOrderNetwork.lean#L58) 与 [`align_strips`](Lean/ThirteenOrderSites.lean#L53)。

## 三　两根断开恰好对应一次同读

在实现 $\sigma$ 中 $u$ 读 B，$z$ 读 C。只交换这两点得到 $\tau$。给 $u$ 的 A 邻点 $a$ 找到 AC 层配对的 $b$。考察 $\sigma$ 的第一帧。

| 初始点 | AC 路接到 $p$ | AC 路没有接到 $p$ |
|---|---|---|
| $a$，初始 A | A | D |
| $z$，初始 C | D | A |

于是 **$a,z$ 第一帧同读，恰好表示它们对能否连到 $p$ 给出了相反答案**。这项条件记为 [`unlikeRoot`](Lean/ThirteenOrderUnlike.lean#L45)，与时间读数的等价见 [`unlike_read`](Lean/ThirteenOrderUnlike.lean#L62)。

若 $a,b$ 在原图外部有 AC 路，再走一步就接到 $z$，二者必定给出相同答案。反过来，若必须使用接根边，则 $a,b$ 在原图中分别接到两根。把 $b$ 那一段延到 $z$，两根又不能相通，所以 $a,z$ 必定同读。见 [`split_of_unlike`](Lean/ThirteenOrderException.lean#L45) 与 [`unlike_of_split`](Lean/ThirteenOrderUnlike.lean#L75)。

由 AC 层至多一对必须借用接根边，符合条件的 $a$ 至多一个。把两行调换，$b,u$ 也同读，且这两次同读的色名互换。确实需要接根边时，在每一列中除这个位置外，其余所有 A 点都只能读另一个色。见 [`split_reads`](Lean/ThirteenOrderRead.lean#L45)、[`split_row`](Lean/ThirteenOrderRead.lean#L66)、[`paired_read`](Lean/ThirteenOrderAcross.lean#L57)。这些结论使用两行受阻的条件，无须再假设两个指定的必经点。

## 四　把两次单翻放回实际十步

沿用 [StarRun](Lean/ThirteenStarRun.lean#L33)。大块为 $P$，小块为 $Q,R$，仍反设没有双重复用。控制位属于外侧 BC。设这个位只含 $u,z$ 且二者相邻，去 $Q$ 的出发行以 $u$ 为 B 端，去 $R$ 的以 $z$ 为 B 端。这些条件写在 [`Sole`](Lean/ThirteenOrderSole.lean#L48)。另用边界环和条件、$P$ 逐行跨组边数取等、反向接根所用的 [bothLost](Lean/ThirteenReverseGate.lean#L39)（任何换组都同时改变至少一个旧 B 点和一个旧 C 点的组别） 和三角形生成闭走条件。这里**没有接触面数限制**。

在第一批沿用 $P_{\iota\eta}\to Q_\eta\to P_{\kappa\eta}$。[`Sole.lock`](Lean/ThirteenOrderSole.lean#L67) 保证 $u$ 在时刻 $0,\ldots,9$ 依次为 BCDBCDBCDB。直接取一个实际接触点即可，因为这一次能担任接触点的只有 $u$。在 $u$ 的外邻点中查看以下两个位置。

| 哪些点有资格 | 何时看 | 选择条件 | 每行最多几个 |
|---|---|---|---|
| 在整块 $P$ 中初色固定为 A | 第一帧 | 与 $z$ 同为 A 或同为 D | 1 |
| 在整块 $P$ 中初色固定为 D | 第七帧 | 与 $z$ 同为 A 或同为 B | 1 |

第一行直接用第三节。第二行要从实际到达的着色向前倒退一次，再按[反向边界](reverse-roots.md)读。第七帧 $u$ 读 C，所以 $z$ 和外邻点都不能读 C。第九帧 $z$ 读 D，固定 D 邻点读 A。由第七、八、九帧的两次转移，$z$ 第七帧读 B 当且仅当在反向的根区内。固定 D 邻点则在根区内才读 A。于是第七帧同读也正是反向的两根例外。见 [`seven_cyan`](Lean/ThirteenOrderSeven.lean#L45)、[`c_seven`](Lean/ThirteenOrderSeven.lean#L71)、[`seven_same`](Lean/ThirteenOrderPrior.lean#L67)。两行的唯一性分别见 [`Sole.first_once`](Lean/ThirteenOrderOnce.lean#L48)、[`Sole.last_once`](Lean/ThirteenOrderOnce.lean#L59)。

### 可以选两份不同的实现

现在取两列共首尾的固定初色外邻点。对任意两个行号 $\eta,\varepsilon$，一份负责第一帧，另一份负责第七帧。存在另一批的行号 $\xi,\chi$，分别配到所需的单翻。

| 观察 | 只交换 $u,z$ 的两份实现 | 同一位置在另一列怎样读 |
|---|---|---|
| 第一帧 | $\iota\eta$ 与 $\iota'\xi$ | 若第一列与 $z$ 同读，第二列就与 $u$ 同读，A、D 对调 |
| 第七帧 | $\kappa\varepsilon$ 与 $\kappa'\chi$ | 若第一列与 $z$ 同读，第二列就与 $u$ 同读，A、B 对调 |

这里**先选好各自的行号，再对每个物理位置同时成立**。并未要求 $\xi=\chi$，也未要求 $\eta=\varepsilon$。反向面板把所有外邻点的 A、D 标签对调，同一条边和同一份点列仍可使用。

选择行号见 [`Sole.forward`](Lean/ThirteenOrderRows.lean#L65)、[`Sole.backward`](Lean/ThirteenOrderRows.lean#L71)。传递见 [`transfer_read`](Lean/ThirteenOrderBridge.lean#L48) 与 [`Sole.transfer_back`](Lean/ThirteenOrderBridge.lean#L59)。完整陈述为 [`Sole.line_law`](Lean/ThirteenOrderResult.lean#L48) 和 [`transport`](Lean/ThirteenOrderTransport.lean#L61)。

## 五　这一结论还缺什么

上面证明了给定两列时的次序约束。面表里的带符号出现次数允许同一三角形多次出现，也可以正反相消。还需要把非零整数贡献与实际列的存在、方向或同等强度的分离关系联系起来。单凭“至多一个”也推不出两个时刻的例外一定同时存在。

证明使用路径收缩、点列归纳、两根分离及实际的时间转移，不依赖平面图构形分类表。一般三块 BC 分支和一般四色证明仍未完成。进入 `four-color/Lean` 运行 `python -B verify.py --replay` 可复核。
