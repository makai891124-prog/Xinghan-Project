# 把所有实现压回一份，失败发生在何处

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [十层整数表](ten-grids.md) · [正负差](two-defects.md) · [互动图](ten-grids.html) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

每个顶点 $x$ 只有十个起读时刻。在第 $i$ 层，若严格超过一半的实现读到 D，就留下一个记号。这样把四十个整数压成一个时刻集

$$
U_x=\{i: 2M_i(x,D)>N\}.
$$

相等时不记。整篇论证不掷硬币，也不指定对半时偏爱哪种颜色。

## 一　两件总能做对的事

**同一点的记号相隔至少三步。** 一个 D 多数会在下一层变成 B 多数，再下一层变成 C 多数。两种不同颜色不可能同时严格过半。见 [`unique`](Lean/FourteenPulseFieldTable.lean#L67)、[`sparse`](Lean/FourteenPulseFieldWindow.lean#L53)。

**同一条边不能同时在两端落笔。** 若两端都是 D 多数，两项相加就超过了同一批实现数。见 [`disjoint`](Lean/FourteenPulseFieldWindow.lean#L61)。

原来的[时刻集证明](ten-lift.md)还需要一件事。沿任意实边，在任意连续三层中，至少有一端留下过记号。若全部做到，稀疏、互斥、覆盖三条就都成立。三角面环绕逐个为零，边界却给十，所以总有做不到的地方。

## 二　一处失效可以读出两种分歧

考虑以第 $i$ 层结尾的三层。某点这三层全无记号，恰好等价于第 $i$ 层 B、C、D 三种颜色各自都不过半。原因是前两层的 D 计数依次移到了当前的 C 和 B。见 [`gap`](Lean/FourteenPulseFieldWindow.lean#L47)。

在一条失去覆盖的边上，两端同时满足这个条件。A 又不能在相邻两点同时严格过半。因此

* 在同一层，两端的 B、C、D 都不过半。
* 至少一端连 A 也不过半。

证明见 [`spread`](Lean/FourteenPulseFieldLocate.lean#L54)、[`witness`](Lean/FourteenPulseFieldResult.lean#L47)。把整数表换回固定五位的真实着色，得到 [`diffuse`](Lean/FourteenTenSlicesResult.lean#L65)。

这解释了为什么“逐点找最常出现的颜色”不够。即便每个单点都有一个最常出现的颜色，若它的占比没有超过一半，两个相邻点最常取同一色完全可能。还要保留哪些联合读数，取决于分歧如何连成整体。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
