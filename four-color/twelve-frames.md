# 一条共边上的三个原点和十二架坐标

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [整块入象限](whole-quadrant.md) · [三次会面互动图](three-regions.html) · [高维乘积](frame-product.md) · [沿边走](walking-closure.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

取多边形的一段真正的共边，在它的相对内部挑一点，暂记为 $(0,0)$。用局部正交标架把这段边写在 $y=0$ 上。整张图可以旋转，这个坐标只跟着眼下这条边走。

取充分小的 $d>0$，使 $(-d,0),(0,0),(d,0)$ 都在这段边内。上、下两侧各读一小片

$$
U:\ -d<x<d,\quad d<y<3d,
\qquad D:\ -d<x<d,\quad -3d<y<-d.
$$

局部只有两侧的直边附近可以这样取。这里保留整片的每一个点。若原图有曲边或其它接触，先要说明所取局部满足哪一种几何条件。以下的抽象图论证明只用有向边和两侧的身份。

## 让原点与转角一起选

先把原点移到 $o$，记平移后的坐标为 $(X,Y)$。暂时固定上片的目标为 $++$。

| 位置 | $o$ | 读出的坐标 | 上片 | 下片 |
| --- | --- | --- | --- | --- |
| 左移 | $(-d,0)$ | $(X,Y)$ | $++$ | $+-$ |
| 居中 | $(0,0)$ | $(X+Y,Y-X)$ | $++$ | $--$ |
| 右移 | $(d,0)$ | $(Y,-X)$ | $++$ | $-+$ |

中行相当于把坐标轴旋转 $45^\circ$，省去一个公共正比例。由于上下片的纵坐标绝对值严格大于横坐标绝对值，两处符号都确定。右行相当于把坐标轴旋转 $90^\circ$。三行都可以再转整数个直角，同时把上下片的标签送去新的位置。

于是四种起始方向各有三种转移。十二个标准选择与十二种有序异号对一一对应。这里的一一对应只在选出的标准标架中成立。平面上连续移动的其它标架可能产生完全相同的符号。

见 [`whole`](Lean/FourteenMovingOriginChart.lean#L88)、[`exact_chart`](Lean/FourteenMovingOriginChoice.lean#L49)、[`forward`](Lean/FourteenMovingOriginChoice.lean#L31)、[`back`](Lean/FourteenMovingOriginChoice.lean#L34)。Lean 在整数点上证明了稍强的不等式版本，省去上片的上界和下片的下界。存在性可取 $(0,2d),(0,-2d)$。上述实数版直接由严格不等式验证。

## 让这条边重新回到原图

设原图上的参考点为 $a$，非零切向量为 $b=(b_1,b_2)$，再记 $Jb=(-b_2,b_1)$。映射 $p\mapsto a+p_1 b+p_2 Jb$ 把局部边送到任意方向。用 $b,Jb$ 再分别取内积，得到局部坐标乘 $b_1^2+b_2^2>0$。正比例不改变符号，原点仍然在这条边所在的直线上。

见 [`right_angle`](Lean/FourteenOriginPlaneScale.lean#L30)、[`orientation`](Lean/FourteenOriginPlaneResult.lean#L29)、[`along_edge`](Lean/FourteenOriginPlaneResult.lean#L42)、[`neighborhood`](Lean/FourteenOriginPlaneResult.lean#L36)。把一条有向边的两侧交换后，取对应有序对的标准标架，交换两次回到原标架。见 [`reversed`](Lean/FourteenMovingOriginChoice.lean#L60)、[`double`](Lean/FourteenMovingOriginChoice.lean#L63)。

这里得到了一个局部的、可以反向操作的选择。可以从符号对找标架，也可以从标架找符号对。为什么很多条边能选到彼此相容，还要看[同一区域怎样认出自己](frame-product.md)。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
