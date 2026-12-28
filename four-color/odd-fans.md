# 绕同一中心走一段，空位读数怎样制约次序

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [空位主文](empty-place.md) · [改五张报告](wheel.html) · [撤去初始名字](free-symbols.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

从[四项表](four-slots.md)取任意一份相容标价 $p$。固定中心 $x$，依次看 $xv_0v_1,\ldots,xv_{n-1}v_n$。每一步都要在同一张图上真有这个三角形。允许重访、折返和路径合并，不要求经过整个邻域。

## 一　一条开口的整数等式

对任意符号 $a$，记一张四项表中它的重数为 $c$。所有表都相同。令 $E_y=[p(y)=a]$，令 $R$ 是 $v_1,\ldots,v_n$ 里读到 $a$ 的次数，$H$ 是 $n$ 次空位读到 $a$ 的次数。逐项相加，

$$
n c+ E_{v_n}=n E_x+2R+H+E_{v_0}.
$$

两次走过同一张面就要数两次。只有打开的两端差一次，所以会留下端点修正。即使四项有重复，这仍是整数等式，见 [`sum`](Lean/FourteenGapFanCycle.lean#L51)、[`loop`](Lean/FourteenGapFanCycle.lean#L64)。

以下要求四项互异，$a$ 属于其中之一。只要 $a$ 不等于中心值，就有

$$
E_{v_0}+E_{v_n}\equiv n+H\pmod2.
$$

也就是说，要判定两端对某个名字的回答是否改变，知道段长与整段空位中这个名字的次数奇偶就够了。见 [`interval`](Lean/FourteenGapFanOpen.lean#L27)。

## 二　相邻次序的一个结论

取非空一段。左侧紧挨着它的面报 $a$，右侧紧挨着它的面报 $b$。假定 $a,b$ 在段内都没有出现。**那么 $a=b$ 当且仅当段长为偶数。** 见 [`between`](Lean/FourteenGapFanResult.lean#L27)。

若 $a=b$，两端点都不能取 $a$，所以段长为偶数。反过来，若段长为偶数，两个端点都不能取 $a$，也都不能取 $b$。在段内第一张面上，中心、起点和空位都不能取这两个值。若它们不同，只剩一个位置却要放下两个值，矛盾。

特别地，连续三项不能是 $a,b,a$ 而 $a\ne b$，见 [`no_skip`](Lean/FourteenGapFanResult.lean#L51)。这条检验在轮上的每个起点都适用。

## 三　回到原处

若 $v_n=v_0$，中心值从不出现在空位。另三个值各有 $2R+H=n$。奇数步时，它们各在空位上出现正奇数次。所以只读空位就能认出四项中哪一个是中心。见 [`zero`](Lean/FourteenGapFanOdd.lean#L34)、[`other`](Lean/FourteenGapFanOdd.lean#L41)、[`required`](Lean/FourteenGapFanOdd.lean#L59)。

- 五步时，三个正奇数之和为五，次数只能为三、一、一。见 [`five`](Lean/FourteenGapFanFive.lean#L59)、[`triple`](Lean/FourteenGapFanFive.lean#L54)。那个三必须连在一起。若分成两段，中间有两个非空间隙，总共只剩两项，因此有一个间隙长一，违反上一节。这个最后的五圈读法是对已验证引理的直接推论。
- 两个相邻中心各有一条奇数步回路时，它们本来就不同。一个中心没露出的值，必在另一个中心周围露出。于是四个值全在空位里出现。这时只须给出至少四种面符号，并使[同簇的指定相容](free-symbols.md)，见 [`four`](Lean/FourteenGapFanPair.lean#L47)、[`no_pins`](Lean/FourteenGapFanPair.lean#L63)。

项目同表场景的五邻中心确有这样一条五步路，见 [`hub`](Lean/FourteenGapFanResult.lean#L60)。没有从中推出它必有另一个相邻奇扇心。

## 四　这里的五步和之前的五步

这里始终在**同一份实现**里，沿着相邻的三角形走。此前[十时刻的论证](twelve-defect.md)在一次次改变实现，追踪同一个实际顶点。空间上走完五步，不能当作时间上执行了五次换色。现在多了一条能在每个时刻分别核对的式子。要比较两个时刻，仍需给出哪些位置、哪些符号或哪些重数共同保持的证据。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
