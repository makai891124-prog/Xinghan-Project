# 同一条轨道上的十步分组回返，最早可以隔几步再发生？

**星汉计划 · 观测与四色 · 第十三次推演补充**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [第十三次总览](two-halvings.md) · [十四步边权](fourteen-clock.md) · [连续三席](three-seats.md) · [十五步](fifteen.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

**至少隔三步。** 这里证明一个必要下界，没有给出恰隔三步的实例。定义

$$R_i\quad\Longleftrightarrow\quad M_i=M_{i+10},$$

等式要求在支撑内每一点都成立。[`at_most_one`](Lean/ThirteenOverlapsResult.lean#L63) 证明，在同一张图的实际受阻轨道上，$R_i,R_{i+1},R_{i+2}$ 至多一个成立。这条结论不要求只有两种或三种分组，也不要求轨道在二十步后闭合。

它和[上一轮的十五步引理](fifteen.md)给出不同的限制。后者针对相隔五步的两个十步窗口。不能由此断言相隔三步或四步也都不可能。

## 一　把十四步边权用在十步上

观察第 0 至 10 帧。保留逐帧合法性、固定图、支撑上的 $D\to B\to C$ 规则及前七帧规定的五圈读数。具体条件为 [`run`](Lean/ThirteenWindowTenRun.lean#L37)。这一次在原来九个信号的位置依次写入

$$
C_0,\ B_0,\ D_0,\ D_1,\ D_2,\ D_3,\ D_4,\ D_5,\ D_6 .
$$

于是每三项仍判定同一时刻的 C、B、D，边权只读第 0、2、6 帧。第 7、8、9 步的 D 继续约束边的两个端点。只要 $M_0=M_{10}$，就能恢复[十四步证明](fourteen-clock.md)中所有相邻点条件。见 [`run.three`](Lean/ThirteenWindowTenRun.lean#L71)、[`run.tail`](Lean/ThirteenWindowTenFlat.lean#L37)、[`run.line`](Lean/ThirteenWindowTenFlat.lean#L47)。

在这个较短的窗口里，原证明还差两件事。

1. 同一顶点不能同时属于 $C_0$ 与 $D_6$。
2. 每个三角形至少有一点属于 $C_0\cup D_6$。

第一条约束一点，第二条约束一张面。若两条都对，原边权仍使每个三角形的环量为零，外圈仍为 2，只是五席循环挪了位置。见 [`run.flat`](Lean/ThirteenWindowTenFlat.lean#L73)、[`run.outer`](Lean/ThirteenWindowTenRim.lean#L45)、[`run.obstruction`](Lean/ThirteenWindowTenRim.lean#L57)。故在有边界消去律的图上，一个十步分组回返必定破坏至少一条。

## 二　一次回返必须改变一个 BC 点

假设所有点的 C 判定都在十步后保持。由于 $C_{10}=D_8$，同一点不能再同时读 $C_0,D_6$。

若某张面上三点都不读 $C_0,D_6$，由 $C_0=C_{10}$ 也都不读 $D_8$。第 8 帧三点不能为 C，因为 $C_8=D_6$，又不能为 D。因此三点只剩 A、B，矛盾。参见 [`run.hit`](Lean/ThirteenWindowTenChange.lean#L42)。

两条均成立，就触发了第一节的矛盾。故 [`run.changeC`](Lean/ThirteenWindowTenChange.lean#L64) 得到 C 判定改变的顶点。分组没有改变，所以该点恰为 $B\to C$ 或 $C\to B$。十步后五圈色名复原时，这个点必在五圈外。见 [`run.inside_flip`](Lean/ThirteenWindowTenResult.lean#L47) 和 [`film_flip`](Lean/ThirteenWindowTenResult.lean#L59)。这还没有断言每个 BC 分量都翻动。

在这个点向前再读一步。旧 B 变 C，旧 C 变 A 或 D。因此改变的两次读数在下一步必然分组不同。于是 $R_0$ 与 $R_1$ 不相容，见 [`one_step`](Lean/ThirteenOverlapsTwo.lean#L60)。

## 三　错开两步时，真正需要的是共用一张面

假设 $R_0$ 和 $R_2$ 同时成立。在第 2 至 12 帧应用第一节。由 $R_2$ 已有十步分组回返。还须核对的两个集合变成

$$
C_2=D_0,\qquad D_8=C_{10}.
$$

它们在同一点不能相交。否则这个点从 D 变为 C，违反 $R_0$。见 [`first_point`](Lean/ThirteenOverlapsFirst.lean#L53)。

假设它们的并漏掉一张面。第 0 帧该面三点异色且没有 D，必为 A、B、C，故两点属于 BC。第 10 帧同一张面三点异色且没有 C，必为 A、B、D，只有一点属于 BC。这与 $R_0$ 相矛盾。

形式证明 [`first_face`](Lean/ThirteenOverlapsFirst.lean#L61) 把这一计数写成逐点析取。对面上每点，若两次都未命中，就必须第 0 帧为 A 或第 10 帧为 B。相邻两点不能同时满足其中同一项，两个选项无法容纳三个点。

这样两条缺失条件都由前一个窗口给出。[`two_apart`](Lean/ThirteenOverlapsTwo.lean#L39) 只用两段重叠的十一帧和第二个位置的边界消去律。两段共享第 2 至 10 帧，禁止重新选择其中某个点的读数。

## 四　对任意起点使用同一个结论

[`fly`](Lean/ThirteenFlightsSpin.lean#L57) 每一步重算真实双色分量，只在支撑内使用新色名。[`make_film`](Lean/ThirteenFlightsFlight.lean#L48) 证明它符合需要的传色条件。[`slice`](Lean/ThirteenFlightsFlight.lean#L60) 将起点推到任意第 $i$ 步，[`along`](Lean/ThirteenOverlapsResult.lean#L39) 同时把有向面表转到相应起读位置，内部三角形一张也不换。结合两种错位的矛盾即得 [`gap_two`](Lean/ThirteenOverlapsResult.lean#L46)。

这是一条关于**同一条轨道**的结论。另一个初始实现仍可能在另一时刻回返。要排除多个起读位置分别只有三种分组，还要把不同实现放回同一个合法实现集合。见[连续三席](three-seats.md)。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
