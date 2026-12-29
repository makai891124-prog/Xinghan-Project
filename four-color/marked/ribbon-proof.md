# 把一份回返读数分给所有匹配

[两个正方形](ribbon.md) · [实验 26](ribbon.html) · [复核](ribbon-checks.md) · [形变与匹配的已有背景](signals.md)

设有限闭网的每个三价点有三个互异的边名，每个边名恰在两处出现，允许平行边。以下公式只用邻接关系。假如另有不经过任何顶点的独立圆，请先分开处理，[圆上的读数](signals.md)是独立因子。此处从顶点表取得边名，不能表示那种圆。

## 两层加法

四元素域记作 $Q=\{0,1,\omega,\omega^2\}$，其中 $1+\omega+\omega^2=0$，$\omega^3=1$。域的特征为二，$a+a=0$。写非零值时用指数 $c_e\in\mathbb Z/3$，其中 $c_e=0$ 表示取值 1。让 $C$ 为每处三条边的指数互异、同一边两端指数相同的所有赋值。点表 $d$ 也在每条边上取除以三的余数。

乘积泡沫在 $(E_1,E_2,E_3)=(0,0,1)$ 的读数见[上一章](needle.md)和[推导范围](signals.md)。下文只对已经写下的有限代数模型作推演。

$$ Z(d)=\sum_{c\in C}\omega^{\sum_e d_e c_e}. $$

内层加法在指数里，按三取余。外层加法在 $Q$ 中，成对相消。把所有 $c$ 换为 $-c$，可见 $Z^2=Z$，故值只有 0 或 1。

## 第一次拆开，把若干条边限制在同一个值

任选完美匹配 $M$。用 $e_i$ 表示只在边 $i$ 为 1 的表。将虚线的点数分别平移 0、1、2，再把结果相加。

$$
 F_M(d)=\sum_{k\in(\mathbb Z/3)^M} Z\!\left(d+\sum_{i\in M}k_i e_i\right)
 =\sum_{c\in C,\ c|_M=0}\omega^{\sum_e d_e c_e}.
$$

理由是在某条虚线上，$1+\omega^{c_i}+\omega^{2c_i}$ 在 $c_i=0$ 时是 1，否则是 0。各条虚线可以按任意顺序做这次筛选。因此 $F_M$ 与虚线最初放了几个点无关。Lean 对应 [`Needle.exact_pool`](../Lean/FifteenNeedleRelease.lean)。

移去 $M$ 后每个顶点还接两条边。于是余下的边排成若干条互不碰面的环。任何留下来的赋值都要在每条环上交替使用 $+1,-1$ 两个指数。有奇环就没有留下来的赋值。若全为偶环，每条环都有两种独立起法。此时哪怕两条环被许多虚线相连，全部虚线的指数已经固定为 0，两侧没有剩下的冲突。

## 第二次拆开，让方向翻转自己说明会不会相消

给偶环 $R_j$ 的各边交替写上 $\sigma_e=+1,-1$，令

$$ D_j(d)=\sum_{e\in R_j}\sigma_e d_e\pmod 3. $$

交换一个环的两种方向，只把它自己的 $D_j$ 取负。全为偶环时，分配律给出

$$ F_M(d)=\prod_j\left(\omega^{D_j(d)}+\omega^{-D_j(d)}\right). $$

每个因子在 $D_j=0$ 时是 $1+1=0$，另外两种情况都是 $\omega+\omega^2=1$。规定空积为 1。因而 **$F_M(d)=1$ 当且仅当余下没有奇环，并且每条环的 $D_j$ 都不为零**。定义 $B_M(d)$ 为这项判据的 0 或 1。

形式证明将每个环压到一个代表边。先在有参考赋值的情形下翻转一个分量，证明两半读数能通过对求和变量换名准确配对。再沿路径消去参考赋值，只保留相对正负。这里的正负是走过的步数的奇偶，与平面坐标选哪一个原点无关。

## 第三次合拢，同一张点表的九票怎样算回一票

每一份合法赋值 $c$ 恰好产生一个完美匹配 $M(c)=\{i:c_i=0\}$。它若还满足 $c|_{M'}=0$，则每个顶点上 $M'$ 与 $M(c)$ 选中的是同一条边。在闭网中这就保证 $M'=M(c)$。因此上面的各份没有遗漏、没有重计。

$$
 \boxed{Z(d)=\sum_{M\ \mathrm{perfect}}B_M(d)\pmod 2.}
$$

这个恒等式对每一张点表同时成立。可以用它直接评价某张点表，也可以借某一个 $M$ 的非零汇总来指导逐边选点。后一种方法不需要列出所有匹配。

### 最小性限于哪一件事？

固定一个余图全为偶环的 $M$，余图有 $r$ 条环。要使 $F_M(d)=1$，若某个环上没有任何非零点数，便有 $D_j=0$。所以在 $M$ 外至少要标记 $r$ 条边。每环任选一条边放一点达界。再按[奇数分支](ribbon.md)依次选择 $M$ 中的点数，得到 $Z(d')=1$，实线上的点都保持原样。立方体上存在只动虚线就令 $Z=1$ 的例子，足以防止把最小性移到别的命题上。

### 取掉已给的匹配，会得到什么？

$$
 (\exists d,\ Z(d)=1)\quad\Longleftrightarrow\quad
 (\exists M,\ M\text{ 是完美匹配且余图全为偶环}).
$$

左推右由总票数为奇得到。右推左用每环一点和逐边选点。右端也等价于存在合法三边着色。分解本身尚未使用平面性。想证明无桥平面三价网一定成功，仍要解释平面性和无桥性在哪一步强制产生见证。

匹配分解有既有研究背景，参阅 [Kronheimer–Mrowka 第 5 节](https://arxiv.org/pdf/1710.05002#page=33)。本仓库的 [`alternate`](check_probe.py) 也早已使用匹配作数值对照。这次把固定匹配的判据、每环一点的最小性、逐边选点及全部匹配的复原统一写进 Lean。没有据此主张这些恒等式的首创权。

## 形式化从哪里读

按 [`FifteenRibbonSum.lean`](../Lean/FifteenRibbonSum.lean) 反向追踪即可。命名空间为 `Xinghan.Marked.Ribbon`。

|要核对的句子|入口|
|---|---|
|一个顶点选中一个位置，其他两条边互为下一步|[Step](../Lean/FifteenRibbonStep.lean) 中的 `Matching`、`Next` 和 `Even`|
|沿任意闭步行的奇偶相容，等价于存在一致交替的赋值|[Signs](../Lean/FifteenRibbonSigns.lean) 的 `realizable`|
|每个连通分量选一次，钉住后整条传播|[Pins](../Lean/FifteenRibbonPins.lean) 和 [Roots](../Lean/FifteenRibbonRoots.lean)|
|翻转保持合法，求和时换名|[Switch](../Lean/FifteenRibbonSwitch.lean)、[Filter](../Lean/FifteenRibbonFilter.lean)、[Split](../Lean/FifteenRibbonSplit.lean)|
|每个分量抽一个因子，余项不为零|[Product](../Lean/FifteenRibbonProduct.lean) 的 `factor` 和 [Finish](../Lean/FifteenRibbonFinish.lean) 的 `complete`|
|拿掉参考颜色|[Test](../Lean/FifteenRibbonTest.lean) 的 `oriented` 和 [Balance](../Lean/FifteenRibbonBalance.lean) 的 `criterion`|
|每环一点，完成虚线，并证实线下界|[Anchors](../Lean/FifteenRibbonAnchors.lean) 的 `solve` 和 [Minimum](../Lean/FifteenRibbonMinimum.lean) 的 `optimal`|
|拆成互斥的各份再相加|[SplitAll](../Lean/FifteenRibbonSplitAll.lean)、[Matching](../Lean/FifteenRibbonMatching.lean) 的 `unique_part` 和 [Sum](../Lean/FifteenRibbonSum.lean) 的 `parity`、`bridge`|

Lean 用任意有限三元组表、边名相等判定与连通关系表述。`Even` 的字面含义是沿闭步行传播的符号自洽。每条边有两个端点的普通闭网里，沿着环走一圈就能判定这一条件。Lean 的集合分解和选代表用到经典逻辑。可执行实现另外沿边追踪，按实际顺序选择代表。Lean 没有验证 Python、网页和几何泡沫到有限模型的全套翻译。
