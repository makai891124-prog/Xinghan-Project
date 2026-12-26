# 每个分量都能保向，能找到同一个起点吗？

**星汉计划 · 观测与四色 · 第六次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [下一轮的同一方格](coherent-loop.md) · [上轮的两块问题](two-blocks.md) · [本轮整数绕数附证](return-index.md) · [二位交互例子](return-directions.html) · [Lean 索引](checks/proofs.tsv) · [公理审计](checks/axioms.tsv)

> 马凯的问题是，把同一张真实图上全部内部实现放在一起，利用空间邻接和时间回返的共同限制，能不能选到一份起点，使所有自由 BC 分量在十步后同时保持原来的朝向？

**仍缺少普遍存在性证明。** 上一轮已知，在有三角面抵消证书的两块情形中，任何真正连续受阻十步的起点都不能让全部 BC 分量保向。因此我们要在“所有起点都受阻”的反设下，从另一条独立的理由推出共同保向。若成功，这个反设便无法成立。

这次得到一个独立的充分条件、一条必要的负相关定理，以及对翻转分量的空间限制。三者在 [`full_obstruction`](Lean/ReturnSpectrum.lean#L188) 中使用同一张图和同一批起点。以下说明为什么它们还没有构成矛盾。

## 一、从两个开关看量词

先想象两个独立朝向 $x,y$。一次回返使它们变成 $(y,\neg x)$。沿着这个规则走，

$$
00\longrightarrow01\longrightarrow11\longrightarrow10\longrightarrow00.
$$

第一位在 $00,11$ 保向，第二位在 $01,10$ 保向。每位各有一半机会保持原样，两批起点却恰好错开。把规则改成 $(y,x)$，两位各自仍有一半机会保向，这一次却有两个共同起点。

| 映射 | 第一位保向数 | 第二位保向数 | 同时保向数 | 两位异或是否改变 |
|---|---:|---:|---:|---|
| $(y,\neg x)$ | 2 | 2 | 0 | 每次改变 |
| $(y,x)$ | 2 | 2 | 2 | 从不改变 |

[下载交互页](return-directions.html)后在本地浏览器中打开，切换两条规则就能看到同样的单方向读数如何给出不同的联合读数。第一条映射的周期、各自保向、没有共同起点与异或翻转见 [`quarter_test`](Lean/ReturnSpectrum.lean#L215)。这里只在检验一种推理。这两个抽象映射尚未被实现为实际五轮的换色轨迹。

## 二、同一组坐标上的十步

取平面五轮，删去轮心，保留五条圈边。五邻点依次为 $p,q,r,s,t$，固定起始色序 $A,B,A,C,D$。第一位把 BC 与 AD 分开。整张同边界实现表至多出现两张第一位读数。许多定理不要求另加等重假设。涉及两块之间的双向转移时，两边都要有起点。形式假设见 [`Setup`](Lean/ReturnMap.lean)。

固定其中一块及一份参考着色。碰到固定点的双色分量朝向已定。每个自由 BC 或 AD 分量相对参考着色有一个二值朝向。记所有开关为 $K$，其中的 BC 开关为 $B_*$。初始实现由 $\sigma\in\{0,1\}^K$ 唯一给出。

沿用[第五轮的五步规则](two-blocks.md)。每步按当时实色检验 BC 路、BD 路及旧分量的干扰边。三项同时出现就从当前相对位置 $p$ 交换 AC 根分量，改从 $s$ 起读，色表依次换为旧 $C,D,B,A$。五步后统一对齐色名，记为 $F$。任何一步检验放行，都已有双重复用的证明。

令 $\Omega$ 是从第一轮到第二轮十次都受阻的起点集。每个 $\sigma\in\Omega$ 的第一位读数经两轮复原。于是 $F^2$ 的末态可用**起点的同一批分量**读成 $T\sigma$。每个开关位的变化等价于该分量每个顶点实际变色。见 [`return_cell`](Lean/ReturnMap.lean#L85)、[`out_exact`](Lean/ReturnMap.lean#L95)、[`turn_iff`](Lean/ReturnMap.lean#L109)。对提前退出的起点，Lean 中的函数仍有形式值，所有真实回返计数均将这些值排除，见 [`exit_of_dead`](Lean/ReturnMap.lean#L65)。

## 三、把所有保向条件在同一行上相乘

取一组要观察的 BC 分量 $L\subseteq B_*$。对 $S\subseteq L$ 定义

$$
\chi_S(\sigma)=(-1)^{\sum_{i\in S}\sigma_i},\qquad
C_L(S)=\sum_{\sigma\in\Omega}\chi_S(\sigma)\chi_S(T\sigma).
$$

$C_L(S)$ 数的是这组位的异或保持次数减去异或改变次数。空方向 $C_L(\varnothing)=|\Omega|$。这与第五轮单看出口函数的系数含义不同。

对固定起点，把每个分量的保向指示量相乘，

$$
\prod_{i\in L}\left(1+(-1)^{\sigma_i+(T\sigma)_i}\right).
$$

只要有一个观察位翻转，乘积就为零。每一位都保向时乘积为 $2^{|L|}$。展开乘积、再对起点求和，得到

$$
\boxed{\sum_{S\subseteq L}C_L(S)
=2^{|L|}\#\{\sigma\in\Omega:\forall i\in L,\ (T\sigma)_i=\sigma_i\}.}
$$

见 [`diagonal`](Lean/ReturnWalsh.lean#L40) 与 [`positive_iff`](Lean/ReturnWalsh.lean#L62)。**同一份起点**出现在每一个因子中。若把每位各自的保向率相乘，二位例子中的两条规则就无法区分了。

### 如何落回真实的带符号容斥

针对末态符号 $+1,-1$ 分别构造两张见证表 $E_+,E_-$。在每个被选中的末态分量上取一名代表，逐位合成符号条件。先沿第二轮真实换色的逆像把条件拉回中间，再沿第一轮拉回起点。每一步都检查根分量的连通、封闭与当时的联合阻挡。得到

$$
\sigma\text{ 命中 }E_\pm
\quad\Longleftrightarrow\quad
\sigma\in\Omega\ \land\ \chi_S(T\sigma)=\pm1.
$$

旧工程的 $\operatorname{response}$ 对**避开**一张表的起点作带符号求和。因此相减顺序为

$$
C_L(S)=\operatorname{response}(K,S,E_-)
       -\operatorname{response}(K,S,E_+).
$$

见 [`lap_iff`](Lean/ReturnPull.lean#L44)、[`hit_sign`](Lean/ReturnPull.lean#L103)、[`pull_corr_sub`](Lean/ReturnPull.lean#L111)、[`pull_diagonal`](Lean/ReturnPull.lean#L134)。另附一个[通用单点盒编码](Lean/ReturnBoxes.lean)，证明任意有限布尔条件都可编码。上述真实换色的逆像构造本身不需要先列出所有起点的真值表。事件表仍可能指数增长。

## 四、先让空间邻接决定哪些位值得保留

从这里开始，凡使用十步整数环绕的结论，均额外假设删心图带有[有向三角面抵消证书](Lean/TenChain.lean#L95)。清单中所有三角边相加后，剩下外圈以及成对的反向内部边。它不必用尽图上的全部三角形。一般平面性到这种证书的归约仍未完成。

对每个自由 BC 分量，收集与它构成三角形的 AD 对边。若这些边可以反复剥去叶点直至清空，这个分量即使翻转也不能独自承担十步环绕。将有这种剥叶证书的分量从观测清单中去掉，剩下的位记作 $L_0$。只缩小需要观测的方向，全部顶点、分量和起点仍留在原图上。

[整数绕数附证](return-index.md)给出了更强的逐轨迹结论。对每份 $\sigma\in\Omega$，每个自由 BC 分量可分到一个整数 $n_i(\sigma)$，满足

$$
\sum_i n_i(\sigma)=2,\qquad
(T\sigma)_i=\sigma_i\ \Longrightarrow\ n_i(\sigma)=0.
$$

对可剥叶的分量，这个数也为零。绕数允许正负抵消，不能据此推断恰有两个分量翻转。至少有一个真正翻转的分量承担正的净量，而且换任意局部顶点势都无法消去它。见 [`core_flip`](Lean/ReturnField.lean#L179)、[`partition_ten`](Lean/ReturnIndex.lean#L162)、[`positive_key`](Lean/ReturnIndex.lean#L178)、[`component_units`](Lean/ReturnIndex.lean#L203)。

所以上节的计数公式只取 $L=L_0$ 时，右边就已经为零。若 $\Omega$ 非空，空方向为正，因此**必有一个非空方向满足 $C_{L_0}(S)<0$**。该组位的异或在严格超过半数的受阻轨迹中翻转。读者还可从 [`negative_iff`](Lean/ReturnWalsh.lean#L148) 直接核对“过半”的含义。

还可以继续删位，只要每份两轮受阻的实现仍然至少有一个被观测到的翻转。删到不能再删时得到 $L\subseteq L_0$。每个保留位 $i$ 都有一份自己的起点，在 $L$ 内只有它翻转。此处极小是按包含关系而言。这个更小的 $L$ 也有上述负系数，见 [`shrink`](Lean/ReturnSpectrum.lean#L43)、[`neg_majority`](Lean/ReturnSpectrum.lean#L93)。若能独立证明 $L_0$ 上所有非空方向系数非负，就能推出整块的每份起点都提前有出口，见 [`exit_of_nonneg`](Lean/ReturnSpectrum.lean#L159)。

## 五、一种独立的共同保向证明

把 $L$ 外的起点开关固定到任一串 $a$，让 $L$ 内的位自由选择。如果这个切片的每一份都走完了两轮，那么 $T$ 在这里给出一个从 $L$ 位到 $L$ 位的布尔映射，输出在 $L$ 外不需等于 $a$。

在同一切片内比较只差第 $i$ 位的两份起点。若第 $j$ 位输出也不同，就画一条 $i\to j$ 影响边。输入 $i$ 与输出 $j$ 同向变化记正，反向变化记负。把整个切片内真实出现的影响边放在一起。允许自环，也允许一对位置在不同输入下出现不同符号。

**充分条件。** 若不存在符号乘积为负的有向闭路，则有一个起点同时满足 $L$ 中的所有保向等式。

这个一般原理在布尔网络中已有研究。Adrien Richard 对[布尔网络中的正负环与不动点](https://arxiv.org/abs/1509.07702)的介绍叙述了 Aracena 的相关定理。这里用逐位消去的方式在 Lean 中直接证明切片版本，见 [`fixed`](Lean/ReturnOrder.lean#L131)。

具体来说，固定其他输入，暂把第 $i$ 位设为零，读出它的输出 $u$，再把该位填为 $u$。若填回后这一位不再自洽，就出现从 $0$ 到 $1$ 时输出从 $1$ 到 $0$ 的负自环。消去这一位后，剩余映射每一条新影响都可以提回原图的一条边，或经过被消去位的两条边，并保持符号乘积。因而没有负闭路的条件可以逐位保留下去。最后由递归解回填。见 [`fill_satisfies`](Lean/ReturnOrder.lean#L75)、[`reduce`](Lean/ReturnOrder.lean#L126)。

### 怎样把这个充分条件交给真实图

还可以把“没有负闭路”写成一份局部可检验的证书。给每个分量一个层号和一个可选的反向标记。跨层影响必须从低到高，同层影响在统一调整每个坐标的正反朝向后都为正。反过来，若无负闭路，按互相可达的分量划分层次，并从各组代表沿路径传递方向，就能得到这种证书。见 [`ranked_iff`](Lean/ReturnOrder.lean#L331)。

实际影响还有具体的空间来源。若两份着色初始只改动一个自由分量，而十步后另一分量也改变，目标分量的**每个顶点**都能追溯到源分量的某个顶点。每个时间步允许原地延续，或沿两份真实根分量的单侧差找一条路，直到撞见此前已有的颜色差。见 [`branch_of_miss`](Lean/ReturnFront.lean#L31)、[`ten_source`](Lean/ReturnFront.lean#L104)、[`wire_iff`](Lean/ReturnNet.lean#L65)。另有 [`local_hit`](Lean/ReturnFront.lean#L180)，说明在两份起点与五步终点分别同第一位的条件下，一个最初实色不同的表内顶点，必有一次只在一条轨迹中被根分量命中。

由此得到三个可独立使用的结论。

| 假设 | 得到什么 |
|---|---|
| 仅给任一 $L\subseteq B_*$ 及上述层号和朝向证书 | 该切片内有一份起点提前退出，或有一份真正走完的起点在 $L$ 上同时保向。这里不需要三角面证书。见 [`agree_or_exit`](Lean/ReturnSpectrum.lean#L172)。 |
| 再给三角面证书，并令 $L=B_*$ 或 $L=L_0$ | 第二种结果会违反十步环绕，故切片内存在出口并得到双重复用。只需核对两份都真正走完的输入对。见 [`exit_of_wire_rank`](Lean/ReturnNet.lean#L143)、[`core_wins`](Lean/ReturnSpectrum.lean#L122)。 |
| 给定第四节的极小集 $L$，在某切片里没有出口 | 该切片内必有负闭路，每条边都有时空传播见证。见 [`route_or_success`](Lean/ReturnSpectrum.lean#L110)、[`joint_test`](Lean/ReturnSpectrum.lean#L142)。 |

沿途各条影响边可以由不同的输入对见证。这条闭路处在**影响关系图**中，未必对应一份着色沿真实换色规则完整走过的闭合轨迹。把两种闭路混为一谈会多出一个未经证明的同一性假设。

## 六、第五步也可以放开 AD 朝向

还有一项跨块的加强。设两块分别为 $P,Q$。从 $P$ 的某一实现出发，五次受阻而到达 $Q$。现在允许重新挑选 $Q$ 中的全部 AD 朝向，只要求 B 占用的顶点集和 C 占用的顶点集分别与到达时一致。

即使有这种自由，从新的实现再出发，也不能既连续五次受阻又回到最初的 BC 朝向。原因是前后两段拼接只需要“新 B 等于旧 D，新 C 等于旧 B”这两条递推。第 5 步和第 10 步两条接缝都只用到 B、C 各自的占用。若均能吻合，十时刻圆在每一点都成立，旧的整数矛盾再次出现。见 [`weave_two_seams`](Lean/ReturnSeam.lean#L28)、[`no_seam`](Lean/ReturnSeam.lean#L57)、[`no_reverse`](Lean/ReturnSeam.lean#L119)。

因此在只记录两块的 BC 朝向时，若受阻转移 $x\to y$ 出现，反向 $y\to x$ 的次数必为零。每次统计都允许 AD 取遍所有可选值。忽略 AD 后，同一个 $x$ 可能有多个去向。

在“全表都没有双重复用”的反设下，两边每份都受阻并且落入对方块。记

$$
M_{PQ}(s,t)=
\sum_{\sigma\in P}\chi_s(\sigma_{BC})\chi_t\bigl((F\sigma)_{BC}\bigr).
$$

用相反方向定义 $M_{QP}(t,s)$。按两个方向分别用字符正交性，得到

$$
\sum_{s,t}M_{PQ}(s,t)M_{QP}(t,s)=0.
$$

双空方向的乘积为正。只有一侧方向非空时，至少一个因子是对起点全部自由位的非平凡字符和，故为零。因此必须存在**两边各自非空**的一对方向满足

$$
\boxed{M_{PQ}(s,t)M_{QP}(t,s)<0.}
$$

无需额外假设删去 AD 后的转移可逆。见 [`opposed_zero`](Lean/ReturnSeam.lean#L161)、[`opposite_if_bad`](Lean/ReturnSeam.lean#L280)。

## 七、仍然缺少的那一步

[`full_obstruction`](Lean/ReturnSpectrum.lean#L188) 把单条轨迹的整数贡献、同一组分量上的带符号容斥、每一份外部参数下的负闭路放在了一起。还有第六节的双块异号约束。它们都要求真实的空间路径和颜色，但我们还不能证明这些要求必然彼此冲突。

一个具体的后续问题是，能否在无法剥叶的 AD 对边图上，选出一组冻结参数，使真实传播边允许前述层号与方向标记？若能，[`core_wins`](Lean/ReturnSpectrum.lean#L122) 可以直接接上去。也可以检查更弱的目标，是否空间绕数能够独立排除所有可能的负相关方向。仅凭总绕数等于二，还不能固定哪一个分量对所有起点都承担净绕数。

这两条路线目前都有限制。负闭路的存在只给出必要条件，存在负闭路的映射也可以有不动点。即便解决了有三角面证书的两块问题，更多投影块与一般五邻点归约还需要新的论证。

本轮新增 13 个 Lean 模块、155 条定理及辅助引理，四色子项目累计 1,493 条。[复核方法](README.md#怎样复核)使用 Lean 4.37.1 与 Std。形式证明不调用平面图构型分类库、外部求解器或交互页计算结果。所有求和恒等式和消去论证都对任意有限清单证明。交互页用于解释量词与符号。
