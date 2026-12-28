# 四对能拼起来，余下的冲突落在哪些面上

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [五位地址](square-loop.md) · [只算连到外圈的面](rooted-area.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

留下[上一页](square-loop.md)的前四对。读数按时间排为

$$
p_0,\quad p_2,\quad p_4,\quad p_1,\quad p_3 .
$$

在每张面上，依次记五份报告各自的同号边。相邻两次一定不同。若从左读和从右读完全一样，就称这次记录为回文，形如 $a,b,c,b,a$。其中 $a$ 与 $c$ 可以相同。

## 一　一个面什么时候贡献面积

仍取 $X=p_0\oplus p_1\oplus p_3$，$Y=p_1\oplus p_2\oplus p_4$。

若 $Y$ 变化，$p_1,p_2$ 在这张面上一定选了同一条边。此时，$p_0$ 的边与 $p_2$ 不同，也就与 $p_1$ 不同。又知 $p_3$ 的边与 $p_1$ 不同。所以若 $X$ 也在变化，$p_0,p_3$ 必选了同一条。这正是回文的两个条件。见 [`necessary`](Lean/FourteenMirrorFaceRead.lean#L119)。

反过来，同号边相同的两份读数在这个面上只差一次整体反向或完全相同，见 [`opposite`](Lean/FourteenMirrorFaceEdge.lean#L153)。于是回文面上的 $X$ 是 $p_1$ 或其反向，$Y$ 是 $p_4$ 或其反向。二者能够拼接，因此三点占方格的三个不同角。见 [`active`](Lean/FourteenMirrorFaceRead.lean#L148)。

## 二　单位方格给出的整数

占三个角时，二倍有向面积为 $+1$ 或 $-1$，取决于面的方向。其余面为零，见 [`unit`](Lean/FourteenMirrorFaceScore.lean#L134)、[`rule`](Lean/FourteenMirrorFaceScore.lean#L148)。因此若按面表出现位置计数，记正负回文面各有 $n_+,n_-$ 处，便有

$$
n_+-n_-=2,\qquad n_++n_-=2+2n_- .
$$

前式来自外圈总面积 [`net`](Lean/FourteenMirrorFaceResult.lean#L133)，后式为 [`twice_extra`](Lean/FourteenMirrorFaceResult.lean#L151)。所以至少两个位置要出现冲突。它们可能共用同一条边，不能在此把两个面的位置说成两条不同的边。

## 三　这怎样影响下一份报告

任何能紧接 $p_3$ 的新报告 $p'_0$，在每个回文面上都不能再沿用 $p_0$ 的同号边，因为这条边也属于 $p_3$。所以在这些面上，即使允许把三个读数一起反向，也无法把 $p'_0$ 认作 $p_0$。

选取任意符合四对要求的五份实现，等式都在那五份上单独成立。不同五份对应的冲突位置可以变化。要讨论一条长轨道，还得把重叠时刻的读数当作同一份。先看[去掉不接外圈的部分](rooted-area.md)以后还剩多少。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
