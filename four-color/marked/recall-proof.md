# 一盏复原灯的两个精确代价

[从两本日记读起](recall.md) · [改动存档和图的高度](recall.html) · [复核](recall-checks.md)

下面的字是沿[奇数纬线](latitude-proof.md)向南走的有限命令。斜走写 1，直走写 0。文章和 Python 从旧往新写，Lean 把最近一步放在表头，所以 `t ++ w` 是先执行过去 $w$，再执行后续 $t$。$n$ 是奇数且至少 3。部分引理所用假设更弱。

## 1　先说观察者能问什么

固定起始列与初始朝向。记 $k$ 为跨层步数、$m$ 为斜走次数，左移为正，朝向以四分之一圈为一格。寄存器

$$C(w)=(m\bmod n,\ (2m-k)\bmod4)$$

按分量相加。灯亮的条件是 $C=(0,0)$。称两段记录同效，当且仅当接上每一段共同后续（允许空段）后，灯的回答相同。

给定 $C(w)=(a,b)$，取 $i=(-a)\bmod n$，$j=(i+b)\bmod4$，均取最小非负余数。先斜走 $i$ 步，再直走 $j$ 步，恰好同时复原。这个测试只让一对读数复原。因此，同效等价于 $C$ 相同。

**最短性**。任何成功的后续至少要斜走 $i$ 步。只走 $i$ 个斜步时，直步至少 $j$ 个。多走一整圈要增加至少 $n$ 步，原先的 $j$ 至多为 3。故最短长度 $d(w)=i+j$。$n=3$ 时最短路线可以不唯一。

[Clock](../Lean/FifteenRecallClock.lean) · [Reset](../Lean/FifteenRecallReset.lean) 的 `exact`、`least` · [Route](../Lean/FifteenRecallRoute.lean) 的 `returns`、`real_pair`

## 2　先给两个候选，和完全不知道过去

**两个候选**。同效时无从区分。异效时用较近者的最短测试。只有一对的 $d$ 可以达到 $n+2$，所以 $n+1$ 步足够。取目标 $(n-1,3)$ 和 $(n-1,2)$，任何长度至多为 $n$ 的测试都同时灭。这给出精确门槛。[Deadline](../Lean/FifteenRecallDeadline.lean) 的 `exact_time`

**查明任意一个过去**。无已知时长时，恰有 $4n$ 类。每个目标 $(i,j)$ 都有对应的标准字。给它编号

$$A=4i+((i+j)\bmod4).$$

从当前时刻开始问，按“直、直、直、斜”循环。经过 $4x+r$ 步（$0\le x<n$，$0\le r<4$），斜步 $x$ 个，直步 $3x+r$ 个。复原恰好要求 $x=i$ 且 $3x+r\equiv j\pmod4$，也就是 $4x+r=A$。因此不需复位，问到第 $4n-1$ 次，仍全灭就只剩最后一个编号。第一问是原地看，最多实际移动 $4n-2$ 步。

**下界允许自适应**。甚至允许任意从出发状态重试，每次选任意测试词。看策略树里每次答“否”所走的路径。每问最多圈掉一个过去。若预算 $b<4n-1$，前 $b$ 问圈不到的至少有两个。这两种过去走过相同分支，给出相同输出。形式证明截取预算以内的路径，避免假设全否路径一定能走到策略树底。这是无误差、最坏情形、单灯提问的代价。多灯、可直接读列号、允许误判都改变问题。

[Address](../Lean/FifteenRecallAddress.lean) · [Readout](../Lean/FifteenRecallReadout.lean) · [Silence](../Lean/FifteenRecallSilence.lean) · [Policy](../Lean/FifteenRecallPolicy.lean) 的 `exact_count`、`scan_on_graph`

## 3　时长知道多少，能撤回多少

$k$ 已知时，第二只钟给出 $m$ 的奇偶，第一只给出 $m\bmod n$。$n$ 为奇数，所以恰好给出 $m\bmod 2n$。所有 $m=0,\ldots,k$ 都能实现。状态数是

$$D_n(k)=\min(k+1,2n).$$

允许在指定的时刻继续，设从起点到现在被这些时刻分成长度 $d_1,\ldots,d_s$ 的段，包含起末时刻。对每个允许的时刻都要求任意未来的复原灯答对。精确的最小名字数为

$$\prod_{a=1}^{s}D_n(d_a).$$

上界是每段独立存余数，按段长选进位制。下界用相邻两次存档的差。所有存档读数相同就能用减法消去旧段，推出各段分别同效。每一组段余数都有对应的实际命令串。任何两组不同的数字，必有一个存档时刻的灯可以通过某段后续区别。

总步数 $k$，允许盲退 $0$ 到 $r$ 步，公式变为 $D_n(k-r)2^r$。全退时等于 $2^k$。若外部提供被撤段的斜走余数和时长，可以直接相减。模型没有把外部信息计为免费内部记忆。

[Known](../Lean/FifteenRecallKnown.lean) · [Size](../Lean/FifteenRecallSize.lean) · [Undo](../Lean/FifteenRecallUndo.lean) · [Register](../Lean/FifteenRecallRegister.lean) · [Cancel](../Lean/FifteenRecallCancel.lean) · [Cuts](../Lean/FifteenRecallCuts.lean) · [Archives](../Lean/FifteenRecallArchives.lean) 的 `archive`

## 4　固定一张图，连剩余空间都算上

固定 $k+L+1$ 圈，已走 $k$ 步，只从当前继续，允许在第 $k$ 到第 $k+L$ 步任选一次看灯。每个长度不超过 $L$ 的测试词都补上直步到同一南极前的最后一圈。`trail_prefix` 与 `turn_prefix` 证明此前的位置和朝向逐时刻不变。`chart` 把所有补齐后的记录放进同一个 `Needle.rings n (k+L)`，用相同初始值 $(1,1)$，各自满足最小修复与环带信号条件。改变的是修复列、读数与相应标记。图的边和面固定。

令 $B=D_n(k)$，对 $0\le m<B$ 算上面的 $i,j$。设

$$V=\{m\mid 0\le m<B,\ i+j\le L\}.$$

每个 $V$ 中的元素都有专属测试。其余元素在图内的所有测试都是灭，于是合并成一类。最少的名字数为

$$\min(B,\ |V|+1).$$

这也是一个可执行的编号方法。按余数从小到大列出 $V$，在表中的用其位置，不在表中的统一用表长。下界允许任何采用其他编号的算法。

**门槛**。若 $k\ge 2n-1$，每个 $i<n,j<4$ 且 $i+j\equiv k\pmod2$ 的目标都出现。取 $a=(-i)\bmod n$，$m=a$ 与 $a+n$ 都可行，第二只钟差两格，正好实现给定奇偶性的两种 $j$。总时长加回家步数为偶数。偶数 $k$ 时，$(n-1,2)$ 和 $(n-2,3)$ 都要 $n+1$ 步。奇数 $k$ 时，$(n-1,3)$ 唯一需 $n+2$ 步，次远的 $(n-1,1)$ 需 $n$ 步。最远者可以靠排除得知，故能分清全部过去的充要条件是

$$L+(k\bmod2)\ge n+1.$$

[Fixed](../Lean/FifteenRecallFixed.lean) · [Horizon](../Lean/FifteenRecallHorizon.lean) · [Room](../Lean/FifteenRecallRoom.lean) 的 `local_memory` · [Parity](../Lean/FifteenRecallParity.lean) · [Depth](../Lean/FifteenRecallDepth.lean) 的 `exact_room`

## 5　适用范围

第 3 节允许任意未来。第 4 节固定余量，只从当前出发。**不能把有限余量的每一段可见数直接相乘**。单灯观测会把多种永远灭的读数合并，它们在相减时未必仍然同效。若只允许在南端读一次，也要另算。

灯的明灭表示两只钟同时复原。环带形变读数的存在有[另一条证明](needle.md)。两种读数意义不同，先前的几何图形、局部边标、移去某个点后的求值也都不能从这一盏灯中普遍恢复。
