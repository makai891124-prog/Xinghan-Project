# 把四个色名都收走，观察者还需要看见什么？

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [对谈原声](../reflections/2026/voices.md) · [上一轮](four-seats.md) · [动手试一次](frame-fields.html) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

> 一维观测者看到亮、暗、亮。第一下和第三下，凭什么说是同一个来源？

这是从[年末对谈第 04 至 07 节](../reflections/2026/voices.md)提炼出来的问题。先前我们把颜色拆成两位，保留一位，沿时间追踪另一位。这一回再往前退一步。每个观察者都能换自己的零点。在谁也认不出别处的色名时，哪些关系能传下去，哪些信息必须一起传？

这篇把马凯说的“一簇簇标价场”暂作两层理解。**标价**是给局部现象一个可比较的读数，**标架**是读数依赖的原点与方向。二者如何对接，交给具体的等价命题检验。这里的方向只说三个离散位置之间的循环次序，不要求平面带有长度、角度、正交坐标或统一的物理时钟。

## 一　先说明观察者究竟拿到了什么

固定项目中的[同表五轮](real-reduction.md)。把中心拿走，保留五个物理位置的循环次序、三角面表、顶点与边的身份，以及沿一条公共边哪两个面相接。只在实际支撑内比较颜色。一个内点可以看见环绕自己的相邻三角面，五圈上的点看见一列，头尾有区别。

假如连公共边的身份也撤去，两个互不相干的三角形可以发来完全相同的报告。它们是否共用一个顶点，这份报告回答不了。以下推导把相接关系写在输入中。**同一个名字、同一个读数、同一个对象，分别需要证据。**

每个点 $x$ 给出边 $xy$ 一个三格读数 $U_x(y)$。观察者可以把自己所有读数同时加上 $a_x$，别的点可以选自己的 $a$。在一张定向三角面 $(x,y,z)$ 上，留下

$$
s_x(y,z)=U_x(z)-U_x(y)\pmod 3.
$$

换零点后，这个差保持不变，见 [`unchanged`](Lean/FourteenGaugeLocal.lean#L47)。只要求三处读到的差一致且非零，于是每个面只剩 $+1$ 或 $-1$。更换方向约定要格外小心。单独把一处的正负颠倒，公共面的协议可能被破坏。全表一起反号则保留相等关系。

## 二　这一步到底丢了什么

取一条公共边 $xy$，两侧第三个点叫 $z,w$。两个观察者都从 $x$ 朝 $y$ 读，比较 $xyz$ 和 $xyw$。这两次转向相同，当且仅当 $z,w$ 同色。沿原面表读时，公共边在两面中的朝向恰好相反，比较前要把其中一面的符号取反。见 [`labels`](Lean/FourteenCreaseLabel.lean#L32)、[`fold_read`](Lean/FourteenCreaseLabel.lean#L50)。

只记每条公共边两侧的第三点是否同色，能恢复多少？先让两份着色在一张三角面上通过改名相符。跨一条边，新第三点若与旧第三点同色就照抄，否则它只能用前三色外的唯一余色。沿顶点周围的扇形邻接，再沿支撑内的路径，校准传到所有面。见 [`fan`](Lean/FourteenCreaseFan.lean#L61)、[`all_faces`](Lean/FourteenCreaseDisc.lean#L41)、[`transfer`](Lean/FourteenCreasePattern.lean#L36)。

**精确的损失是一次全局改名。** 对两份已经合法的着色，以下三件事等价。

1. 可以通过一次全局改名让两份着色在整个删点支撑上逐点对齐。
2. 每条公共边的两侧第三点是否同色，两份着色回答一致。
3. 对每个有向面，两表符号处处相同，或处处相反。整个表只选一次。

Lean 证明见 [`fold_iff`](Lean/FourteenCreasePattern.lean#L77)、[`sign_iff`](Lean/FourteenCreaseResult.lean#L61)、[`exact_reading`](Lean/FourteenCreaseResult.lean#L85)。这个结论还不保证随便填一张符号表就能产生着色。任意两份回答相同的合法实现可以互相对齐，和一份回答究竟有没有实现，是两个问题。

## 三　反向还原，再问存在性

把一面的符号写成 $\sigma_f$，一个点周围的读数记成

$$
q_x(\sigma)=\sum_{f\ni x}\sigma_f\pmod 3 .
$$

[从局部读数恢复颜色](local-integrals.md)证明了以下两步。

* 全部内点满足 $q_x=0$，就能恢复删点图的合法四色，逐面取回给定的正负号。每份合法着色也给出这样的场。
* 五圈上的 $q_x=0$ 恰好表示左右两邻复用了同一个颜色。能补回中心，当且仅当存在一个内部平衡的场再让相邻两席同时归零。允许改换整份内部实现。

这就是 [`four_iff_sign`](Lean/FourteenSignFieldResult.lean#L65)。五个位置各自都有只在该处归零的真实符号场，见 [`each`](Lean/FourteenTripleFieldLocated.lean#L59)。困难恰好落在“各自”与“同时”之间。

这一出发点与 Heawood 的三角面赋号相遇。球面三角剖分上逐顶点模三平衡与四色的关系已有历史，见 [Heawood 生平回顾，第 11 页](https://mathshistory.st-andrews.ac.uk/LMS/heawood_lms_obit.pdf#page=11) 和 [Eliahou、Gravier、Payan 的论文摘要](https://www.sciencedirect.com/science/article/pii/S0095895601920660)。这里在项目自己的五边界面表上重建了允许各点独立换零、双向保留面读数和外圈检验的推导。没有调用既有四色定理，也不主张这些表示法的首创权。

## 四　再把“能分开”当作待检验的命题

[三簇判据](field-clusters.md)只翻一簇面，用一次读数检验它能否单独活动，再测两簇交叠贡献。允许两簇共用面。[同一内点的四种组合](triple-fields.md)进一步把三份完整实现逐面相乘。若找不到出口，三份异席读数必须在同一个内点留下共同的痕迹。

我们从局部原点可以独立移动，走到了哪些面可以独立翻动。前者是描述自由，后者会改变可以观察到的事实。把这两种自由分开，是这次回到原问题带来的直接收获。

**仍待证明**　一般五轮场景总能找到相邻两零。这里给出可核对的等价、充分条件与必要限制。它们尚未合成不依赖构型分类的一般四色证明。可先打开[七张面的小实验](frame-fields.html)，看一次换零、一次单面破坏、一次整簇修复。

接着读[三阶绕数](winding-field.md)、[允许留空的两簇](blank-faces.md)与[不可绕过的跨根边](root-strip.md)。

[相邻簇对的开关](relative-fields.md)给出所有同第一位重填的相对表达。也可[在九点图上交换读数](moving-path.html)。

[一位的补全判据](binary-field.md) · [旧流的传递](odd-flow.md)

[模四观测保留的另一种面和](face-cuts.md) · [选面实验](two-units.html)

[相邻面交换](face-switch.md) · [同号标记与奇度流](switch-signs.md) · [共同绕行](switch-routes.md)

[两份报告合在一起能恢复多少](two-readings.md) · [九点删标记实验](trim.html)

[拿走三点，只留下一个空位](empty-place.md)

[平面与格点的亲手比较](planes.html)

[如何验证两簇确实独立](two-free-fields.md) · [五点互动](kernel.html)

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
