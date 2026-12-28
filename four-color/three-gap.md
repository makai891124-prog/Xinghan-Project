# 相隔三步的一张面，怎样约束整批实现？

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [六个起点](six-starts.md) · [分组增长](block-growth.md) · [连续四席](four-seats.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

[六个起点](six-starts.md)中唯一剩余的间距是三。设同一条真实受阻轨道在两个相隔三步的起点均有十步分组回返。把第一次起读**之前一帧**记作第 0 帧。现在有

$$
M_1=M_{11},\qquad M_4=M_{14}.
$$

[`witness`](Lean/ThirteenStitchedResult.lean#L57) 给出的结论有两层。

1. 在给定的有向面表上可以选定一张面及其一个顶点 $x$。第 1、4、11、14 帧在这个点依次读到 **B、B、C、C**。
2. 对任何从同一五轮、同一位置出发的另一条受阻轨道，只要它也满足这两次回返，且第 1、4 帧的分组分别与前一条轨道相同，就有
   $$
   X_4(x)=C\quad\Longrightarrow\quad X_{11}(x)=C.
   $$

第二条中的 $x$ 与第一条完全相同。第一份实现恰好使逆向蕴含失败。若以第一次起读为第 0 步，四个时刻就是 0、3、10、13。此处选点确实用到起读前一帧，后文从同一批初始实现向前走九步来获得它。

## 一　给每个角留下两次分组与两次根区信息

给面上的每个顶点记录第 1、4 帧是否属于 BC，得到两位。另记 $N,F$ 分别表示它参加了第 $0\to1$、第 $3\to4$ 步的 AC 根区交换。这里的根区来自两个不同的时刻。

定义三项条件。

* 三个角的两位读数两两不同。
* 三个角都不属于 $N$，也都不属于 $F$。
* 指定角 $x$ 在两帧都属于 BC。

在这三个条件下，上面的正向蕴含成立。形式证明见[精确条件](Lean/ThirteenStitchTape.lean)和 [`carries`](Lean/ThirteenStitchCarry.lean#L19)。第二项中的两个限制都保留。用[根路径逐点传递](six-starts.md)分别复核两处交换，便知替换初始实现时，只要两次分组保持，三项条件全部不变。见 [`preserve`](Lean/ThirteenStitchedAlign.lean#L53)、[`at_vertex`](Lean/ThirteenStitchedReuse.lean#L52) 和 [`window.reuse`](Lean/ThirteenStitchedReuse.lean#L68)。

### 少一次根区核对会怎样

若只保留后一处避根条件，下面三份逐点记录可以同时通过三角形上逐帧异色、传色规则、两次分组回返和相应的局部根标记复原检查。每行十五个字母，从第 0 帧读起。

| 点 | 0 至 4 | 5 至 9 | 10 至 14 |
|---|---|---|---|
| $x$ | BCDBC | AADBC | DBCDB |
| $y$ | CDBCA | DBCDB | CDBCA |
| $z$ | DBCAD | BCAAD | BCAAD |

$x$ 在第 4 帧为 C，第 11 帧为 B。$y$ 的前两帧为 CD，所以它属于第一个根区。这个例子只反驳放松后的**局部记录推理**，没有声称整张真实图可以产生这些记录。

## 二　外圈如何强迫这样一张面出现

沿用[十七项记录](six-starts.md)，令 $P(x,y)$ 为[四对端点谓词](Lean/ThirteenStitchArrow.lean)的并，$W(x,y)=[P(x,y)]-[P(y,x)]$。下列字母解释保留在源码中，便于逐项复核。

| 记号 | 逐点含义 |
|---|---|
| $x_0,x_1,x_{t+2}$ | 第 0 帧为 C、第 0 帧为 B、第 $t$ 帧为 D |
| $\mathrm{off}(x_t,x_{t+1},x_{t+2})$ | 第 $t$ 帧为 A |
| first、later | 第 1、4 帧分别属于 BC |
| near、far | 参加第一、第二处根区交换 |

若一张面不具备前三项条件加上指定角的 B B C C 记录，边上的标记就必须在同一端延续，故环量为零。此处允许先循环移动面，把任一符合条件的角移到首位。见 [`follow`](Lean/ThirteenStitchFollow.lean#L15)、[`curl`](Lean/ThirteenStitchCurl.lean#L23)。

沿第 0 帧的物理五圈，边权是 $1,0,0,1,0$，见 [`border_weight`](Lean/ThirteenStitchedRim.lean#L60)。因此任何对应的有向面表都至少有一个非零面，见 [`charged`](Lean/ThirteenStitchedCharged.lean#L48)。取出它的实际顶点，才得到 [`contact`](Lean/ThirteenStitchedContact.lean#L57)。这里没有把总和 2 解释成两张不同的面。

## 三　从一个角返回全部实现

先固定上述非零面，把其余实现的两次分组与它对齐。相应的根区是同一顶点集合。面上每个角的传色规则由同一条真实轨道逐步给出。于是 [`carry`](Lean/ThirteenStitchedResult.lean#L45) 对每份实现都作用在同一个 $x$ 上。这个顺序使得比较第 4、11 帧 C 出现的次数成为可能。见[分组增长](block-growth.md)。

发现这组边权使用了局部记录和线性约束的计算探索。正式验证对任意面使用统一谓词，展开布尔条件和整数等式，无需平面图分类。上表也记录了为何必须谨慎检查交叠的两份读数。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
