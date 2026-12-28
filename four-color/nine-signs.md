# 只改两张相邻的面，能不能补中心就变了

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [打开交互图](two-units.html) · [原九点图](moving-path.md) · [区域不等式](face-cuts.md) · [两个输入](port-pairs.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

[先点开图](two-units.html)。甲、乙的五圈完全相同，内部只交换 $V,W$。固定甲的十一张面和，可以补回中心。固定乙的十一张面和，哪怕连五圈都允许重填，也没有一份合法全图着色。见 [`contrast`](Lean/FourteenNineSignsResult.lean#L60)。

这里的“不可以”有明确的固定条件。整张图本身显然可以四色。这个例子分开的是两份面和各自允许的延拓，不能用来否定一般四色，也没有模拟十步回返。

## 一　把面和都列出来

颜色的编号在三行之间**保持同一套** $A=0,B=2,C=3,D=1$。$O$ 是五圈外的中心，邻接五个圈点。顶点和边表见 [ExchangeDisk](Lean/FourteenExchangeDiskModel.lean)。

| 记录 | P | Q | R | S | T | U | I | V | W | O |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 甲 | A | B | A | C | D | D | A | B | C | 空 |
| 乙 | A | B | A | C | D | D | A | C | B | 空 |
| 保留甲的面和 | A | C | B | A | B | B | D | C | A | D |

| 定向面 | PQU | QRS | QSU | USI | IST | PUV | UWV | UIW | ITW | TVW | TPV |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 甲与第三行 | +2 | +2 | −2 | −2 | +2 | −2 | +2 | +2 | −2 | −2 | +2 |
| 乙 | +2 | +2 | −2 | −2 | +2 | −2 | −2 | +2 | −2 | +2 | +2 |

交换只改变共用 $VW$ 的 $UWV,TVW$ 两张面。一张升四，一张降四，全盘净和不变。见 [`changed`](Lean/FourteenNineSignsModel.lean#L33)。原来[改道图](moving-path.md)中还有六张面变号的说法。那六张记录三类边方向的循环次序。这里的两张记录模四边值的整数和。两种观测故意分开。

## 二　甲如何成功

在甲中，$RS,TP$ 各有一个输入。$RS$ 与 $QR$ 同属 $QRS$，一个减一，另一个加一。$TP$ 的单位经 $TPV,PUV,PQU$ 改到 $PQ$，途中 $PV,PU$ 按所写方向各加一，反向同时减一。两条内边都没超出 $[-1,1]$。逐面核对，原来的整数和全部保留。按 $P=0$ 积分就得到表中第三行。

[`finished`](Lean/FourteenNineSignsModel.lean#L47) 检验全图的每条实际边，[`preserves`](Lean/FourteenNineSignsModel.lean#L51) 检验十一张面，[`adjacent`](Lean/FourteenNineSignsModel.lean#L56) 检验输入已在 $PQ,QR$。这是一份给定的着色见证。

## 三　乙为什么失败

先限制为相邻的两个正输入。$TPV,TVW$ 总和四，内割边只有三条，迫使 $TP$ 有输入。$QRS$ 索取一个单位，迫使 $QR,RS$ 至少有一个输入。这两条都不与 $TP$ 相邻。见 [`forbidden`](Lean/FourteenNineSignsBound.lean#L64)。

但会不会有别种输入形式，仍然可以补中心？只要多读两张面，就能把这种可能也排除。下面**不要求固定五圈颜色或输入形式**。

1. $TPV,TVW$ 的共用边两向相消。剩余的四条边有向和为四，故每条都为 $+1$，特别是 $W_{TP}=1$。以 $P$ 的余数作零点，$T$ 只能是 1。
2. 一张和为正二的面上，每条边都非负。由 $PQU$ 得 $W_{PQ}\ge0$，所以 $Q$ 是 2 或 3。由 $IST$ 得 $W_{ST}\ge0$，所以 $S$ 也是 2 或 3。
3. $QRS$ 中的 $SQ$ 要求 $W_{SQ}\ge0$，且相邻点异色。因此 $S=3,Q=2$。现在 $P,T,Q,S$ 已经占满四种余数。

见 [`forced`](Lean/FourteenNineSignsBound.lean#L48)、[`residues`](Lean/FourteenNineSignsResult.lean#L26) 和 [`block`](Lean/FourteenNineSignsResult.lean#L44)。全称否定只用这五个正面，未枚举任何内部着色。

## 四　哪个步骤还不能推广

在这张图里，通过交换 $V,W$ 可以使阻碍出口的五面条件失效。换一张图，目标的两个相邻面即使一正一负，也没有理由可以自由调换。共边在一份实现里的绝对值至多为一，两次读数之差至多为二，把正二改成负二却要转移四个单位。还必须检查共边以外有哪些路径能一起承担这次调整。这个差别是后续局部手术要对付的约束。

[为什么这一次能换](face-switch.md) · [交换中共用哪条路](switch-routes.md)

[从甲和乙走到同一份面和](nine-trim.md)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
