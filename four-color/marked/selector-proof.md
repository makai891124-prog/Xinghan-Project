# 二值筛选、永久同像和逐步补记的精确界限

[六步的例子](selector.md) · [动手试验](selector.html) · [核验](selector-checks.md)

## 1　定义能看到的东西

取正窗口 $W=r+1$。阈值比例为 $p/q$，$q>0$，$0\le p\le q$，用整数比较。输入只有一维的 0 和 1。第一步的变化量为 0，其后相邻位不同记 1，相同记 0。$s$ 是从头到现在的步数，$D=\min(W,s)$。当前名次为 1 加上最近 $D$ 个变化量中严格小于当前值的个数。恰当 $q\cdot\text{名次}>pD$ 时发送当前输入，否则发一个空格。接收者知道空格的位置。

以过去 $w$ 为起点，记 $z$ 为此前最多 $r$ 个变化量中零的数量。当前两种尝试的最大名次是 $1+z$。在第一步，两个尝试的名次都是 1。其他时候重复末位的名次为 1，改变末位的名次为 $1+z$。两种输出完全相同的充要条件是

$$q(1+z)\le pD.$$

此时输出只能都是空格。[Gate](../Lean/FifteenSelectorGate.lean) 的 `rank_exact`、`prefix_stable` 和 [Ambiguous](../Lean/FifteenSelectorAmbiguous.lean) 的 `two`。Lean 用最新一步在表头，传输时恢复成正序。

## 2　第一处丢失

给定最长字数 $k$。能对所有输入无损恢复，也等价于对每一段可能后续都能正确预测[复原灯](recall-proof.md)。后一个等价说的是**对所有输入都可以保证**。对于某一对特定的命令串，同效未必要求原字相同。

若 $p<q$，保证成立的充要条件是

$$p\min(W,k)<2q\quad\text{且}\quad(k\le W\ \text{或}\ pW<q).$$

第一步必保留。只要包含最开始那个零变化，换步的名次至少为 2。它离开后可以低到 1。当两道门槛都没有触发时，每种过去下两种下一步输出不同，依次解码即可。反过来，前面交替写 0、1，最后一个位置分成两个可能。在第一段，换步名次能降到 2。在第二段，让窗口中的过往变化全为 1，就能降到 1。两条过去只有最后一位不同，故两只钟的读数不同，有后续能让灯分开。

|条件|第一处可能丢失的命令编号|
|---|---|
|$p=q$|1|
|$pW<q$|不会丢失|
|$q\le pW<2q$ 且 $p<q$|$W+1$|
|$2q\le pW$ 且 $p<q$|$\lceil 2q/p\rceil$|

例如 $W=16$，比例为 $1/16$ 时，第一处在第 17 步。比例为 $1/4,1/2,3/4$ 时依次在第 8、4、3 步。这里的门槛取决于平手时怎样排名。

[Visible](../Lean/FifteenSelectorVisible.lean) · [Witness](../Lean/FifteenSelectorWitness.lean) · [Threshold](../Lean/FifteenSelectorThreshold.lean) 的 `threshold`、`first_loss`、`completely_off`。

## 3　对所有未来永远同像

假设 $p<q$ 且上述保证失效，取一对只有末位不同的同像记录。分歧发生前必有原末位 $a$。从分歧之后开始，两边都重复 $a$ 共 $W$ 次。

第一步重复 $a$ 时，一边连续重复，名次是 1。另一边先变到相反位、再变回 $a$。此前的变化量中刚加入一个 1，零的个数不可能增加，窗口有效长度不可能减少，所以第二次变化仍被隐藏。再往后两边都重复同一个字，名次都是 1。满 $W$ 步后，筛选器依赖的全部过去都已经相同。所以任意共同后续的完整公开记录都相同。

两条历史的列号和朝向之差不会被一段共同的加法消去。因此存在读灯时刻可区分。具体地，若最早碰撞长度不超过 $k$，先给定任何至少 $k+W+n+1$ 次跨层的图，都能构造两条命令，只改一处。它们在**同一张面表**上均达到最小修复且有环带信号。某一层复原灯答案不同，筛选输出从头到尾一致，之后继续任意共同命令也仍然一致。用到[两个候选的期限](recall-proof.md)，读完后以相同的直步补齐整张图。

[Mask](../Lean/FifteenSelectorMask.lean) · [Hide](../Lean/FifteenSelectorHide.lean) · [Permanence](../Lean/FifteenSelectorPermanence.lean) 的 `under_forever` · [Globe](../Lean/FifteenSelectorGlobe.lean) 的 `same_globe`。

## 4　只看当前灯，比恢复两只钟弱多少？

取 $n\ge3$ 为奇数，$W\ge10$，比例 $1/2$。以**两份筛选记录完全相同但此刻灯号相反**为条件，最短长度恰为

$$n+(n\bmod4).$$

下界对任意 $p<q$ 成立。全直的字不能被冒充。第一次斜走在全零变化之后发生，名次等于窗口有效长度，必然露出。如果一份记录有另一个同像的过去而自己灯亮，就至少有一次斜走。斜走总数是 $n$ 的倍数。少于 $2n$ 步时必须恰为 $n$，直步数与它模四相同，至少再有 $n\bmod4$ 步。

上界直接写出。表中字从左往右执行。

|宽度|亮灯字|灭灯字|末尾再接|
|---|---|---|---|
|3|`001011`|`001010`|不接|
|$n\equiv1\pmod4$|`101111`|`101011`|两边都接 $n-5$ 个 1|
|$n\equiv3\pmod4,\ n\ge7$|`1101001111`|`1101001011`|两边都接 $n-7$ 个 1|

前三对固定字的等像由直接代入验证。后两行都以相同的 1 结束，共同追加的 1 永远是重复步，名次相同。亮灯字斜走 $n$ 次，灭灯字少一次，列号不同。这里给出的三个见证是同一族纬线图的输入，未做平面图构型枚举。

[Straight](../Lean/FifteenSelectorStraight.lean) · [Lower](../Lean/FifteenSelectorLower.lean) · [ShortWords](../Lean/FifteenSelectorShortWords.lean) · [Earliest](../Lean/FifteenSelectorEarliest.lean) 的 `exact_lamp` · [Lamps](../Lean/FifteenSelectorLamps.lean) 的 `face_pair`。

## 5　有多大必要才补记一位？

保留原记录，每步输出后接收端必须立即恢复这一时刻的状态。额外通道为一条连续二进制串。编码器可依赖全部过去和本步，不能另发长度、停顿、时钟或带外标记。两种当前输入若产生相同主记录、不同观察状态，各自的附加串不能是对方的开头。否则用适当的后续位填上，接收端无法知道当前要读到哪里。这一条件由 `Instant` 明确定义，不假设码长预先相同。

若当前有歧义，两串都不能空，至少各一位。若没有歧义，零位就够。因此逐步试算两种输出，仅在相同处发送当前位，即在**每个具体输入上**都使附加总位数最少。`consume` 还证明任何正确报文后接额外的位和标签，都只读到应读的位置。`recovers` 推出精确还原。这里的逐步比较不适用于允许延迟或把最终答案另行编码的总成本。

[Repair](../Lean/FifteenSelectorRepair.lean) · [Instant](../Lean/FifteenSelectorInstant.lean) 的 `works`、`need_both`、`optimal_bits`。
