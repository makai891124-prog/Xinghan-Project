# 七块为什么是十二点

[互动实验](field-lab.html) · [球面图怎样画](BELT-LIMIT.md) · [侧标记公式](SIDE-MARK.md) · [研究目录](README.md)

沿用[球面图族](BELT-LIMIT.md)，每圈有 $k\ge3$ 块，图有 $9k+2$ 个顶点。每条边把一个筹码送给一个端点。问怎样放圆点，才能使[合格方案数](FIELD-PARITY.md)为奇数。

**最少的总点数恰好为**

$$d_{\min}(k)=3+3\left\lceil k/3\right\rceil.$$

上取整就是有余数时再进一位。记 $d$ 是使 $k+d$ 能被 3 整除的最小非负整数。每块都在紧挨 $X_i,L_i$ 的内圈点放一点，北极放三点，南极放 $d$ 点，其余为零。摆法只看位置和块数，不需要先求着色。

|块数|顶点数|各块合计|北极|南极|最少总数|
|---:|---:|---:|---:|---:|---:|
|3|29|3|3|0|6|
|4|38|4|3|2|9|
|5|47|5|3|1|9|
|6|56|6|3|0|9|
|7|65|7|3|2|12|
|10|92|10|3|2|15|

## 一条能用于任意有限图的移点规则

先说明为什么只算空块会漏掉三点。设 $M(m)$ 是一份标记 $m$ 的[四元素域读数](FIELD-PARITY.md)，$|m|$ 是总点数。对任意有限图和**任意指定的顶点** $v$，证明了

$$M(m)\ne0\quad\Longrightarrow\quad
\exists q\le m,\quad |q|+3\le |m|,\qquad M(q+3\mathbf{1}_v)\ne0.$$

这里 $q\le m$ 是逐点比较。先从原摆法里去掉至少三点，再把三点放到 $v$。并没有说随意挑走哪三点都行。若原摆法已最省，那么只能去掉恰好三点。

**推导。** 用 $f$ 表示每个顶点取到的域元素，$P(f)$ 表示所有边的权重乘积。对所有赋值求和时，撞色的项自然为零。所有值同时加 $c$，每条边权不变。因此

$$M(m)=\sum_{c\in\mathbb F_4}\sum_f
f(v)^3 P(f)\prod_i(f(i)+c)^{m(i)}.$$

要检查这个等号，可对每个 $c$ 把 $f$ 换成 $f+c$，乘积内的两份 $c$ 消去，而 $\sum_c(f(v)+c)^3=1$。

把每个括号拆成两项，选 $f(i)$ 就保留此处一点，选 $c$ 就去掉此处一点。去掉 $s$ 点的项都带 $\sum_c c^s$。这只有在 $s$ 是正的三的倍数时才留下。左边非零，则展开后至少有一项非零，从而得到上面的 $q$。Lean 用逐点递推做这一步。

应用时指定 $v$ 为北极，移完以后，仍要给每块的六个内部顶点合起来至少一点。北极又在所有补片的内部之外。所以总数至少是 $k+3$。再由三角剖分上的总点数只能是 $6,9,12,\ldots$，下界就到了表里的那一列。

## 为什么摆法真的达到下界

下面计算整图，所有字母都指四元素域里的颜色。令北极为 $a$，南极为 $h$。在第 $i$ 块，令

$$x=X_i,\quad l=L_i,\quad r=R_i,\quad y=X_{i+1},\quad j=L_{i+1}.$$

七条外边的乘积是

$$(a+x)(x+l)(l+r)(r+y)(r+j)(l+h)(r+h).$$

[侧标记](SIDE-MARK.md)要求 $r=a$ 并乘 $(x+l)(a+y)^2$。这条规则只对合法外圈证明过。用它之后，可以把外部求和扩大到所有取值，因为撞色边已经使七边乘积或另一块的乘积为零。

### 第一步，把借来的两项归还给下一块

要求 $r=a$ 后，本块的乘积分成

$$\underbrace{(a+x)(x+l)^2(l+a)(l+h)(a+h)}_{\text{本块}}
\;\underbrace{(a+y)^3(a+j)}_{\text{下一块}}.$$

沿整圈相乘，每一块都会收到上一块送来的 $(a+x)^3(a+l)$。这一步用到 $y,j$ 真的是下一块的 $x,l$，共用点上没有两份独立变量。只要 $a,x,l$ 互不相同，$(a+x)(x+l)(l+a)=1$。出现相同值时可由零因子检查等式。整理后，本块留下

$$\mathbf{1}_{r=a}(a+x)^3(x+l)(a+l)(l+h)(a+h).$$

### 第二步，每块只留下两极之间的一个因子

先加 $r$，只有一项。接着用

$$\sum_x(a+x)^3(x+l)=a+l,\qquad
\sum_l(a+l)^2(l+h)=1.$$

第一个等式用到 $(a+x)^3$ 恰好抹掉 $x=a$ 的一项，第二个等式将变量平移 $a$ 后只剩三次幂的和。这样每块加完都只剩 $a+h$，整圈的贡献是 $(a+h)^k$。

### 第三步，收回南北两极

算入北极的三点与南极的 $d$ 点，整图读数为

$$\sum_{a,h}a^3 h^d(a+h)^k
=\sum_z z^k\sum_a a^3(a+z)^d
=\sum_z z^{k+d}=1.$$

第一步换元 $z=a+h$。第二步用 $0\le d\le2$，展开后四次与五次幂的和为零，三次幂那项留下 $z^d$。最后用 $k+d$ 是正的三的倍数。到此，给出的标记既达到下界，又确实使端点计数为奇数。

## 复核路线

|作用|Lean 入口|
|---|---|
|平均所有平移，逐点展开|[shiftTotal.start](RimProbeArmStart.lean)、[step 与 stop](RimProbeArmStep.lean)、[shiftTotal.reduce](RimProbeArmLower.lean)|
|任意图上的移点规则|[fieldMoment.root、tipCount.root](RimProbeArmRoot.lean)|
|下界|[bandGraph.root_floor、aroundBelt.cost](RimProbeArmFloor.lean)|
|邻块归还因子|[rowEdge.cut](RimProbeArmCell.lean)、[rowIn.join](RimProbeArmJoin.lean)、[beltBase.joined](RimProbeArmGlue.lean)|
|局部与整圈求和|[oneRow.sum](RimProbeArmSum.lean)、[beltAssembly.poles](RimProbeArmTiles.lean)、[huePower.dual](RimProbeArmPoles.lean)|
|给出达到下界的标记|[beltAssembly.unit](RimProbeArmUnit.lean)、[aroundBelt.witness](RimProbeArmBound.lean)|
|两种边编号下的精确最小值|[aroundBelt.minimum、minimum_actual](RimProbeArmExact.lean)|

文件中用 $n+3$ 表示块数 $k$。**这里解决了这一族的最优标记问题。** 移点规则的输入必须已经非零，不能拿来凭空制造第一份非零读数。下一步需要研究一般平面图里哪些局部标记也能像第一步那样把共享因子重新分配。
