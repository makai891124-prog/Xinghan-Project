# 公共 D 点也换根吗？

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [主文](two-halvings.md) · [接触面](star-flux.md) · [六邻点](fan-order.md) · [Lean 入口](Lean/Study.lean) · [声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv)

**是，但要先在同一底图上倒退一次。** 在[三块的十二张接触面取等](fan-order.md)的反设下，控制边 $uz$ 的 A、D 两个第三点都必须换根。对 A 用两份出发行，对 D 用两份出发行各自倒退一步后的着色。若要用十时刻记录读出第二次换根，还要分别找到实际到达那两行的前驱。

总入口是 [`paired_roots`](Lean/ThirteenReverseSwitch.lean#L50)，结论展开见 [`pairedRoots`](Lean/ThirteenReverseSwitch.lean#L40)。沿用平面五圈、有限支撑和指定边界，设同边界的合法实现恰有三种 AD／BC 分组图。无五邻点双重复用，控制位属于 BC，接触面数为十二，邻点沿三角面连通。这里的面数与[原来的对边项数](twelve-defect.md)不同。

## 一　同一条边，四个路障

固定一行 $\sigma$ 使 $u,z$ 依次为 B、C，令 $\tau$ 只翻这一位，故只有这两个点异色。记 $\bar\sigma,\bar\tau$ 为各自倒退一步的着色。表中沿用原五个位置和原色名，$a,d$ 为公共 A、D 邻点。

| 读哪一行 | 哪条路一定存在，且每条都要经过指定点 | 哪一条接根路也有必经点 |
|---|---|---|
| $\sigma$ | $q$ 到 $t$ 的 BD 路经过 $u$ | 接到 $a$ 的 AC 路经过 $z$ |
| $\tau$ | $q$ 到 $t$ 的 BD 路经过 $z$ | 接到 $a$ 的 AC 路经过 $u$ |
| $\bar\sigma$ | $s$ 到 $p$ 的 AC 路经过 $z$ | 接到 $d$ 的 BD 路经过 $u$ |
| $\bar\tau$ | $s$ 到 $p$ 的 AC 路经过 $u$ | 接到 $d$ 的 BD 路经过 $z$ |

前两行中 $a$ 的根在 $p,s$ 间对换，后两行中 $d$ 的根在 $t,q$ 间对换。各自的根都是唯一的。这里没有断言两次对换有固定的相对方向。见 [`priorSwap`](Lean/ThirteenReverseDual.lean#L50)、[`prior_swap`](Lean/ThirteenReverseDual.lean#L72) 和[正向的换根](fan-order.md)。

## 二　倒退一步还能接到五圈吗

这一节的结论更一般。固定一张分组图 $P$，它占全部实现的一半，保留五边界消去律和无双重复用反设。其他实现可以分布在任意多张分组图上。

**离开大块的必要代价。** 给定大块中任意一行和大块以外的任意一行。两者分组不同的位置，必有原来读 B 的点，也必有原来读 C 的点。理由是占半数时外部每行都有来自大块的五步前驱。五步过程中，$s$ 的一个旧 B 邻点、$q$ 的一个旧 C 邻点都会改变组别。即使改选大块里的参照行，由于它们与固定的圈点相邻，初色仍旧固定。见 [`old_two`](Lean/ThirteenReverseGate.lean#L44) 和 [`both_lost`](Lean/ThirteenReverseGate.lean#L70)。

倒退一步的操作是在接到 $r$ 的 AD 分量上互换 A、D。外圈按 $p,q,r,s,t$ 从 $(A,B,A,C,D)$ 变成 $(A,B,D,C,D)$。这个分量的支集只取决于大块的分组，见 [`fromR_eq`](Lean/ThirteenReverseRoot.lean#L48) 与 [`back_one_prior`](Lean/ThirteenReversePrior.lean#L59)。反过来，任何具有后一种边界的合法前驱，沿这一步走回去都会有原来的边界。这里用到了平面性与无双重复用，见 [`closing_legal`](Lean/ThirteenReverseMap.lean#L72)。这一步保留分组及 B、C 点本身的颜色。

假如倒退以后有一个跨 AD／BC 的双色分量在支撑中接不到五圈，就能只交换它。所选两色里恰有 B、C 中的一个。交换改变了分组，另一种旧色的所有点却都保留了分组。把改后的整张图走回去，仍保持这一性质，即使走回时接到 $r$ 的 AD 分量已有变化。这与上面的必要代价矛盾。故倒退一步后，**支撑内每个跨组双色分量仍接到五圈**。见 [`prior_isolated`](Lean/ThirteenReversePinned.lean#L47)、[`prior_pinned`](Lean/ThirteenReversePinned.lean#L80)。

## 三　把反向的图当作正向的图

倒退一步以后反读五个位置，并把颜色重新命名。

$$
(p',q',r',s',t')=(t,s,r,q,p),\qquad
(A',B',C',D')=(D,C,B,A).
$$

这又是标准边界 $A',B',A',C',D'$。同一底图、同一支撑、同一组内外关系。[`mirror_wheel`](Lean/ThirteenReverseWheel.lean#L56) 证明了反读后仍有平面五圈，[`rev_has`](Lean/ThirteenReverseRows.lean#L52) 和 [`rev_from`](Lean/ThirteenReverseRows.lean#L67) 证明两向都覆盖整块。控制边在 $r$ 区外，倒退后 $\bar\sigma,\bar\tau$ 仍只在 $u,z$ 不同，见 [`back_one_pair`](Lean/ThirteenReverseRoot.lean#L82)。

要把[正向论证](fan-order.md)用到反向，还缺一对分别属于两根的邻点。它们来自前文中初色 D、第七时刻读 A 和 B 的那一对。

## 四　怎样接到第七帧

设沿 $Q$ 的一条实际十步过程回到 $P$。外侧的固定 D 点在最后一步没有被交换，对齐后的第九帧为 A。沿用时间从零开始、每步重命名的记号。第七帧不能是 C，因为它与那条固定记录的控制点相邻，后者此刻读 C。第八步的 AC 交换是否触及该点，便只剩两种可能。

| 第七帧 | 第八帧 | 第九帧 | 第八步交换 | 倒退一步、按原色名读 |
|---|---|---|---|---|
| A | A | A | 触及 | 接到 $t$ 的 BD 分量 |
| B | C | A | 未触及 | 接到 $q$ 的 BD 分量 |

这一翻译要对整条路成立。第八帧的 A、C 点恰是倒退一次后按原色名读的 D、B 点。两端连通也随之对应，见 [`prior_time`](Lean/ThirteenReverseTime.lean#L41)、[`before_last_pair`](Lean/ThirteenReverseTime.lean#L66)、[`before_last_hit`](Lean/ThirteenReverseArc.lean#L41)。[`at_seven`](Lean/ThirteenReverseArc.lean#L65)、[`read_seven`](Lean/ThirteenReverseArc.lean#L86) 给出表中读数与接到 $t$ 的等价。未触及时由第二节的接根结论和反向五圈推出接到 $q$。因此两点初色相同且分属两根。在反向五圈上再用一次正向分离，见 [`rev_pivot`](Lean/ThirteenReversePivot.lean#L42) 与 [`rev_exchange`](Lean/ThirteenReversePivot.lean#L66)。

## 五　两种行号不能互相代换

如果 $\sigma$ 以 $u$ 为 B 端，它向 $Q$ 去，却是经 $R$ 回到大块的那一半。单翻得到的 $\tau$ 正好相反。因此实际使用的两条轨迹是

$$
P_{\iota'(\xi)}\longrightarrow R_\xi\longrightarrow
P_{\kappa'(\xi)}=P_\sigma,\qquad
P_{\iota(\eta)}\longrightarrow Q_\eta\longrightarrow
P_{\kappa(\eta)}=P_\tau.
$$

两条轨迹都存在。对**所有**满足这两个返回等式的 $\xi,\eta$，公共 D 点在两条轨迹的第七时刻必然一 A 一 B。这里没有写 $\iota(\eta)=\sigma$ 或 $\iota'(\xi)=\tau$。见 [`sevenAcross`](Lean/ThirteenReverseFlags.lean#L76) 与 [`seven_exchange`](Lean/ThirteenReverseFlags.lean#L80)。

因此在这两份记录里，不能分别给公共 D 点任意指定第七帧。[两列次序与六格矛盾](fan-contradiction.md)将两端另外四个位置逐位对齐，借此排除了十二张接触面的等号。一般三块和一般四色命题尚未证明。推导中有布尔与颜色的局部分支，无需地图分类表或外部计算证书。[复核步骤](README.md)。
