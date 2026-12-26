# 一条负闭路上的见证，能放进同一个方格吗？

**星汉计划 · 观测与四色 · 第七次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [下一轮的共用顶点与四边表排除](shared-vertex.md) · [第六次推演](joint-return.md) · [上轮整数绕数](return-index.md) · [四开关实验](coherent-face.html) · [定理索引](checks/proofs.tsv) · [公理审计](checks/axioms.tsv)

> 上一次，甲影响乙可以用一份起点见证，乙影响丙又可以用另一份。它们在同一张图上发生，这到底迫使它们共享什么？

**一般存在性问题仍然开放。** 这一轮把「同一张图」的要求落实到了不同层次。任意长的负闭路可以收紧到一个彼此可达的闭集。在一个临界情形中，可以进一步固定其余所有初始位，只在同一个二位方格上，连续看见两条符号冲突的边。两个结论都在指定的无出口假设下成立。

先看临界结论的形状。假定四个自由 BC 分量都满足下文的四边条件，选取非空、更新后仍留在里面的受阻起点集，并排除负自环。任选一个分量 $i$，能找到另一个分量 $j$ 和一份起点 $s$。把「当前十步输出要求翻向」记为活跃，$s^i$ 表示只翻初始位 $i$。下表的每一行都从头检验十步。

| 起点 | $i$ 的净绕数 | $j$ 的净绕数 | 这一对里活跃的是 | 下一份起点 |
|---|---:|---:|---|---|
| $s$ | 1 | 0 | $i$ | $s^i$ |
| $s^i$ | 0 | 1 | $j$ | $s^{ij}$ |
| $s^{ij}$ | 1 | 0 | $i$ | $s^j$ |
| $s^j$ | 0 | 1 | $j$ | $s$ |

其余初始位保持不动。其余分量的**输出**仍可变化，每行另有一个正单位在这对分量之外。前两次更新已见证 $i\to j\to i$ 的负号，四次更新回到完整初态。每次更新所比较的两份轨迹上，源和目标都各有一条 AD 简单闭走，能读到整数环流之差。见 [`square_orbit`](Lean/CoherentFace.lean#L94)、[`make_arc`](Lean/CoherentFace.lean#L50)、[`face_pair`](Lean/CoherentFace.lean#L81)。

这里有三个不同的环。平面上有一条经过 AD 边的闭走，分量间有一条带符号的影响闭路，初始着色表上有一串异步更新。上表说明了后两者的长度为何分别为二和四。它们也都区别于每行内部的两轮五步回返。

## 一、把同一性写进量词

沿用 [Setup](Lean/ReturnMap.lean#L26)。在给定五圈、删点图的有限支撑、合法起始着色和 $A\,B\,A\,C\,D$ 边界下，固定第一位分组，B、C 同组，并假设相应的允许掩码恰有两块。每个自由分量以自己的顶点集合为名。在起点表里比较两份实现时，这些名字始终相同。下文用到环流的命题另要求一份有向三角面表，内部边按重数抵消、外边留下指定五圈。没有从任意平面性假设自动取得这些条件。

记 $I$ 为自由 BC 分量，取 $L\subseteq I$，把其余位固定为 $a$。这也固定了自由 AD 位。给一份起点 $s$ 做两轮真实换色，连续受阻记为 `live`，把末态依原分量读回，记为 $F(s)$。若中途已有出口，就能接回[双重复用](Lean/ReturnMap.lean#L75)。从这里开始，我们在反设下讨论走满两轮的起点。

**为何要找同时保向？** 第六次推演已证明，在上述三角面条件下，走满两轮的起点不可能让全部 BC 分量保向。若在「全都走满两轮」的假设下从方向相容性独立推出一个共同保向点，就能迫使某份真实实现提前退出。对有出口的起点，不把形式函数剩下的值解释成真实十步回返。

### 同一闭集中的见证

每次只把一个活跃位改成当前输出要求的值，即 $s\mapsto s^i$。下一次重新做十步检验。只记两种激活边。

* $i\ne j$ 时，$j$ 在 $s$ 静止，在 $s^i$ 活跃。
* $i=j$ 时，刚写入输出就立刻要求翻回，形成负自环。

从任一起点出发，能进入非空的闭集 $T$，其中任意两份实现都能沿这些单点更新相互到达。证明取可达状态数最小的后继。再往前走，可达集只会缩小，极小性使它保持不变。见 [`terminal`](Lean/CoherentTrap.lean#L166)。

若 $T$ 中没有共同不动点，内部必有一条负闭路。证明把活跃事件写成一对「分量、起始符号」。取祖先集合最小的活跃事件。若没有负闭路，它的祖先对每一位至多指定一个符号。选一份符合这些符号的位数最少的状态。若某个祖先事件仍然活跃，更新它即可再减少一位。于是这一批都静止。任何一次更新若能重新激活其中一个，触发者也属于其祖先，这又与静止矛盾。互达性迫使最初的活跃事件也静止，矛盾。见 [`source_group`](Lean/CoherentTrap.lean#L211)、[`quiet_some`](Lean/CoherentTrap.lean#L236)、[`quiet_closed`](Lean/CoherentTrap.lean#L257)、[`terminal_negative`](Lean/CoherentTrap.lean#L284)。

每条真实激活边还能追溯至实际顶点和双色路径，见 [`active_wire_iff`](Lean/CoherentWire.lean#L87)、[`trap_route`](Lean/CoherentWire.lean#L121)。一般情形允许两条见证边之间有额外的更新。开头的四位结论进一步消去了这些间隔。

### 局部方向怎么标

给每位一个层号 $r_i$ 和符号修正 $p_i$。一条标有起始输入 $b$、更新前目标输出 $d$ 的边要满足

$$
r_i<r_j\quad\text{或}\quad
\bigl(r_i=r_j\ \land\ b\oplus p_i=d\oplus p_j\bigr).
$$

沿闭路层号无法严格增长，只能全程相等。逐边消去中间符号，返回同一位时不可能得到相反的符号。[`local_fixed`](Lean/CoherentWire.lean#L56) 因而只需在一个非空闭集内检查实际激活边。[`trap_clash`](Lean/CoherentWire.lean#L162) 给出相反方向的量词次序，在其假设下先选定一个真实终区，再任取标定，都能在该区找到冲突。

## 二、总绕数为二怎样约束同一份更新

用 $N_i(s)$ 表示分量的原始整数权，五个原始单位为一个净绕数单位。对任意走满十步的 $s$，

$$
N_i(s)\in 5\mathbb Z,\qquad
\sum_{i\in I}N_i(s)=10,\qquad F_i(s)=s_i\ \Longrightarrow\ N_i(s)=0.
$$

见 [component_units](Lean/ReturnIndex.lean#L203)、[`net_sum`](Lean/CoherentPulse.lean#L36)、[`net_zero`](Lean/CoherentCollar.lean#L32)。逆命题暂时不能使用。一个翻向分量也可能留下零净量。

### 在同一条空间闭走上找到不同的时刻

固定分量 $i$。把每个三角面中属于 $i$ 的角对面的 AD 边按面方向记下，保留重复次数。**这份边表在比较两个起点时无须重建。** 即使 $i$ 没有翻转，也能在这份表上读出 $N_i$。证明单独撤去该分量的标记，再用三角面抵消比较两次总量，见 [`fixed_zero`](Lean/CoherentCollar.lean#L103)、[`net_formula`](Lean/CoherentCollar.lean#L152)、[`collar_sum`](Lean/CoherentSquare.lean#L67)。

如果 $N_j(s)\ne N_j(t)$，则两份边权之差在 $j$ 的 AD 对边上不可能等于一个顶点势差。否则沿环相消，净量应相等。反过来，若每条闭走都积成零，可在每个连通分量取同一个根，按路径积分造势。把非零闭走定向后，沿重复顶点切开，保留正的部分，再用模五余数得到一条简单闭走 $C$，

$$
\sum_{e\in C}\bigl(w_s(e)-w_t(e)\bigr)=5k,\qquad k\ge 1.
$$

若 $s,t$ 只差 BC 位 $i$，在**这条闭走**上还能取到权值改变的一条边。它的一个端点在时刻 1 至 9 之间读到了不同的角色。沿两份实际换色记录回溯，差异出自初始分量 $i$。一次 Kempe 交换可能经过整个双色连通分量，所以时刻上界不提供图距离上界。见 [`net_integrates`](Lean/CoherentCollar.lean#L192)、[`potential_iff`](Lean/CoherentCircuit.lean#L88)、[`net_simple`](Lean/CoherentCircuit.lean#L192)、[`detect_on`](Lean/CoherentTrace.lean#L117)、[`jump_of_ne`](Lean/CoherentLoop.lean#L56)。

### 在总量中预留一部分

给活动集 $L$ 每位一个固定的非负额度 $q_i$。冻结掉的 BC 分量按当行真实净量入账。若对该切片里的每份受阻起点都有

$$
\sum_{i\in L}q_i+\sum_{i\in I\setminus L}N_i(s)<10,
$$

则至少有一个 $i\in L$ 满足 $N_i(s)>q_i$。它必然是真实活跃位。全体 BC 都开放时，可以把任意一个单位预留给任意一位。见 [`excess`](Lean/CoherentPulse.lean#L67)、[`none_frozen`](Lean/CoherentPulse.lean#L84)。

引入辅助更新规则 $H_q$，只在超过额度时翻转该位。规则允许的每一步都是 $F$ 允许的一步，所以能先固定原规则的互达闭集 $T$，再为每个可用的 $q$ 各取一个较小的互达闭集 $U_q\subseteq T$。在没有出口的反设下，两层都有负闭路。这里没有要求各个 $U_q$ 相交。见 [`underlying`](Lean/CoherentLoop.lean#L39)、[`enclosed`](Lean/CoherentLoop.lean#L134)、[`paired_loops`](Lean/CoherentLoop.lean#L160)。

对辅助图里一条激活边，比较同一对起点 $s,t=s^i$。若真实输出没有要求 $i$ 马上翻回，则有

$$
N_i(s)\ge5,\quad N_i(t)=0,\qquad
N_j(s)\le q_j<N_j(t),\quad N_j(t)-N_j(s)\ge5.
$$

源和目标各自的净量都变了。因此在这同一对十步轨迹中，两边都得出现前述空间闭走和时间差异。其他分量也可能参与重新分配。这个结论不要求两条闭走相交，也没有断言两边的增减量相等。见 [`pulse_transfer`](Lean/CoherentLoop.lean#L78)。

**要保留两个不同的观测。** $N_j$ 越过额度以前，$F_j$ 可能已经要求翻转。故辅助激活边未必是原映射的影响边。[`zone_exit`](Lean/CoherentJoint.lean#L60) 说明，给定额度条件，只要在合适的非空闭集内成功标定任一种规则，就能得到真实出口。

## 三、如何选择冻结参数

### 先联立，再投影

对于标定 $(r,p)$，把不符合方向要求的边列成禁项。每条边有两份十步记录，需先把两份记录的其余初始位逐一对齐，只允许源位不同，之后才消去 $L$ 中的变量。若先各自投影，就可能把互不相容的起点拼成一条假边。

[`edgeEvents_iff`](Lean/CoherentFreeze.lean#L112) 与 [`badEvents_iff`](Lean/CoherentFreeze.lean#L172) 验证了投影后的事件恰好对应真实影响见证。这里检验整张切片的全部影响边，比只检验闭集内部的激活边要求更高。给定任意有限候选标定表 $Z$，再把「每一种标定都失败」写成事件的交。对冻结参数 $g$ 作带符号容斥，所得系数为

$$
R_Z(t)=\sum_g (-1)^{\langle t,g\rangle}
\mathbf 1\{\text{至少一套候选标定在 }g\text{ 上通过}\}.
$$

$t=0$ 时精确计数。通过多种标定的 $g$ 只算一次，消去的活动位也不会额外乘出 $2^{|L|}$。任一系数非零，就能取出一组冻结参数和一套通过的标定。见 [`obstacles_iff`](Lean/CoherentFreeze.lean#L282)、[`frozen_count`](Lean/CoherentFreeze.lean#L302)、[`frozen_agree`](Lean/CoherentFreeze.lean#L310)。**尚未证明对每张图都存在这样的非零系数。**

### 哪一位可以放心冻结

若分量 $j$ 的有向 AD 对边按重数重排恰为

$$
(a,b),\ (b,d),\ (d,e),\ (e,a),
$$

称它满足[四边条件](Lean/CoherentSquare.lean#L36)。顶点可重复。只知道有四个邻点不够，需核对实际对边表。

沿一条 AD 边，两端的 D 时刻集都避开 8、9。由相邻覆盖和互斥，时刻 0 与 7 分别都只属于一端。单边权至多 3，取 3 要求两端都是长对，即各有两次 D，循环间隔为 4 和 6。四边和若达到 10，就至少有两条边取 3，于是至少三个连续顶点是长对。此时两条对角线中必有一条的两端时刻集相同，其余边权反向抵消。

例如，当一对相对长对都含 0 且不同，只能分别是 $\{0,4\}$ 和 $\{0,6\}$。共同邻居必须含 7。后一个长对在 3、4、5 都没标记，邻居又不能在 4 与前一个长对重合，也不能在 5 与自身的 7 挤得过近，只能补上 3。两名共同邻居因此同为 $\{3,7\}$。另一方向的论证见 [`near_seven`](Lean/CoherentFour.lean#L113)、[`long_diagonal`](Lean/CoherentFour.lean#L140)、[`four_bound`](Lean/CoherentFour.lean#L214)。

反向再用一次不等式，结合五的整除性，得到

$$
N_j(s)\in\{-5,0,5\}.
$$

所以任意冻结这一位，开放其余 BC 位并取零额度，冻结部分仍然严格小于 10。若这时某套标定通过，它给出的共同保向会让开放位的总量降为零，剩下的一位承担不了两个单位，遂推出出口。见 [`square_range`](Lean/CoherentSquare.lean#L138)、[`freeze_square`](Lean/CoherentPulse.lean#L92)、[`square_frozen_exit`](Lean/CoherentJoint.lean#L49)。此处只证明了冻结选择保留了总量矛盾，标定通过还需另证。

## 四、为什么取等时必能在同一个方格中看见冲突

假定每个自由 BC 分量都满足四边条件，$T$ 是非空、所有起点均走满两轮、对真实 BC 单点更新封闭的集合。这里无需预设 $T$ 内互达。

每行总量 10，单列最多贡献 5，故每行至少两位活跃。若无负自环，每一列里的活跃态翻动该列后落入同列静止态。翻一位可逆，这给出单射。于是

$$
2|T|\le\#\{(s,i):s\in T,\ i\text{ 活跃}\}\le |I||T|/2.
$$

所以 $|I|\ge4$。恰有四个分量时，上下两界同时取等。每行两位活跃，各为 $+5$，其他位为零。每列的单射也是满射，故把任意一位翻转仍在 $T$，且该位的活跃性取反。这一步说的是状态集合对翻位封闭，静止位也可用于配对求和。见 [`square_two`](Lean/CoherentDensity.lean#L219)、[`square_density`](Lean/CoherentDensity.lean#L252)、[`square_saturated`](Lean/CoherentDensity.lean#L311)。

### 从总绕数推出两份见证共用中间态

用 $a_i(s)=+1$ 表示活跃，$-1$ 表示静止。每行的四个符号和为零，而且 $a_i(s^i)=-a_i(s)$。任取 $i$，乘上 $a_i(s)$ 后对 $T$ 求和，得到

$$
\sum_{j\ne i}\sum_{s\in T}a_i(s)a_j(s)=-|T|.
$$

因此存在 $j\ne i$ 与 $i$ 的符号列负相关。对这对坐标，把每个起点和翻 $i$、翻 $j$、同时翻两位得到的四个角放在一起。每行被计入四次，至少有一个面的四项和为负。在该面的一个角写

$$
a=a_i(s),\quad b=a_j(s),\quad d=a_i(s^j),\quad e=a_j(s^i).
$$

由沿自身坐标翻位时符号反向，四项和恰好分解为

$$
ab-ae-db+de=(a-d)(b-e)<0.
$$

每个符号只有两种取值。因此两项差都非零，且方向相反。选到 $i$ 活跃、$j$ 静止的角后，翻 $i$ 会激活 $j$，翻 $j$ 会让 $i$ 静止。再用一次自身反向性，就得到文章开头的完整四步。见 [`spin_inner`](Lean/CoherentCurl.lean#L69)、[`curl_face`](Lean/CoherentCurl.lean#L111)、[`curl_algebra`](Lean/CoherentCurl.lean#L127)、[`square_curl`](Lean/CoherentCurl.lean#L195)。

这个分解回答了起初的问题。负相关原先是在整张表上取到的。靠四个角之间的恒等式，我们能把它定位到一个共同的二维面。无需把四位所有实现逐项分类。

### 由此得到一个更小的出口判据

在同一角读出两个交叉差分，定义

$$
D_{ij}(s)=\bigl(N_j(s^i)-N_j(s)\bigr)
           \bigl(N_i(s^j)-N_i(s)\bigr).
$$

开头的方格必有 $D_{ij}(s)=-25$。若 $s_i=b,s_j=d$，两条连续激活边要求局部标定满足

$$
b\oplus p_i=d\oplus p_j=(1-b)\oplus p_i,
$$

这不可能成立。见 [`orbit_cross`](Lean/CoherentJoint.lean#L115)、[`orbit_unmarked`](Lean/CoherentJoint.lean#L139)。

因而当自由 BC 位至多四个、都满足四边条件、非空闭集内无负自环时，可以只指定**一个**锚点 $i$。若对每个 $j\ne i$ 和每份起点，或交叉积不等于 $-25$，或这两条局部边允许相容标定，就必有出口。不同面和不同起角甚至可另选相位。形式陈述见 [`anchor_exit`](Lean/CoherentJoint.lean#L150)。这个判据还没有从一般空间邻接关系中推出。

## 五、一次有用的失败

把空间闭走和真实十步轨迹暂时拿掉。令两对独立开关都按

$$
(x,y)\longmapsto(y,1-x)
$$

给出目标值，把不一致的位记为 5，一致的位记为 0。每对恰有一位不一致，总量恒为 10。每位的输出只读搭档，故没有负自环。可是任意冻结一位、任意指定冻结值，另一个完整的开关对仍可从 $(1,0)$ 开始连续激活两次，见证负二环。见 [`model_total`](Lean/CoherentModel.lean#L32)、[`model_no_self`](Lean/CoherentModel.lean#L38)、[`model_no_fixed`](Lean/CoherentModel.lean#L42)、[`freeze_one_fails`](Lean/CoherentModel.lean#L92)。可以[下载交互页](coherent-face.html)后在浏览器本地试验。

这份模型没有给任何开关配上真实顶点、边界、时刻集或三角面。它只排除了一个推理捷径，即从总量、单列上限和无自环三个条件直接推出存在标定。它没有否定真实平面图上存在额外限制的猜想。

## 六、下一处值得检验的同一性

如果依次观察上表中四份起点，每条固定 AD 边都有四个权值。绕状态方格走一圈，逐边的四次差分必相消。这条恒等式单独使用没有排除力，任意单值函数都满足它。真正需要解释的是，同一个空间顶点在相邻三角面中必须重复使用**同一条十时刻记录**，每条记录还要来自同一换色规则。

一个较小的目标是对某个 $i$ 证明，同一对边表上的这些记录不允许在同一个方格里同时实现两条连续激活和交叉积 $-25$。若能做到，在四位取等、没有即时回翻的条件下便能用 [`anchor_exit`](Lean/CoherentJoint.lean#L150)。其余情形仍需处理负自环、更长的对边表、更多自由分量，以及从两块假设回到一般五邻点的归约。

这里也有一个方法上的收获。抽离方向后，要把每次抽离所保留的共同变量写下来。先投影再配对，可能造出不存在的边。只把各列的符号相加，会丢掉四个角共用其余所有位这一事实。把同一行、同一条空间边和同一对相邻初态分别写入证明，才能看清每一种编码实际保留了什么。

---

本轮新增 15 个 Lean 模块、173 条定理及辅助引理，四色子项目累计 1,666 条。采用 Lean 4.37.1 与 Std。证明使用一般有限求和、路径分解、符号恒等式和整数算术，无平面图构型分类表、外部求解器或交互页输出依赖。[复核方法](README.md#怎样复核) · [总入口](Lean/Study.lean) · [本轮出口条件](Lean/CoherentJoint.lean)
