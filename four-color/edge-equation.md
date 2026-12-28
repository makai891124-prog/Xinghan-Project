# 一个点一个数，一条边再报一个数

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [同一张平面](same-plane.md) · [五进赋值](five-valuation.md) · [返回四项](moments.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

这里不要求平面性，不挑中心，不添顶点，也不要求每条边在三角形里。每个顶点报一个整数。相邻两点报 $a,b$ 时，再给这条边一个整数 $w$，写

$$
J(a,b,w)=(a-b)^2+2(a+b)^2+w^2.
$$

下面四件事等价。

1. 这张图可用至多四个名字着色。
2. 存在顶点报告，使每条边能找到 $w$ 令 $J=20$。
3. 存在顶点报告，使每条边能找到 $w$ 和非零整数 $d$ 令 $J=20d^2$。
4. 存在顶点报告，使每条边能找到 $w$ 令 $J$ 含奇数个因子五。

分别见 [`fixed`](Lean/FourteenEdgeScoreResult.lean#L60)、[`flexible`](Lean/FourteenEdgeScoreResult.lean#L63)、[`exact`](Lean/FourteenEdgeScoreResult.lean#L57)。同一顶点的值要在所有边上同时使用。相反，各边的 $w,d$ 可以独立选。

## 一　把第三个名字消去

接上[四项平方和](moments.md)，

$$
2E(a,b,c)=J(a,b,a+b+2c),\qquad
E(2a,2b,w-a-b)=2J(a,b,w).
$$

见 [`square`](Lean/FourteenEdgeScoreLocal.lean#L32)、[`reverse`](Lean/FourteenEdgeScoreLocal.lean#L37)。若两个端点已经异色，暂借另一个色名填 $c$。把四个名字写成 $1,-1,2,-2$，就有 $E=10$，所以 $J=20$。$w$ 等于第三个值减去第四个值，模五不为零，见 [`ten_edge`](Lean/FourteenEdgeScoreValue.lean#L46)。

反过来，$J$ 所含的五因子个数为奇数时，$2J$ 也一样。把第二个等式用进[逐面除五的结论](five-valuation.md)，这一次直接对每条边使用。顶点 $a$ 可以读 $2a$ 除尽五后的余数。乘二对全部非零余数只是统一改名。

## 二　把边上的数也消去

现在**固定**两个整数 $a,b$。只要问这条边是否有一个合格的 $w$，答案恰好是

$$
a,b\ne 0,\qquad v_5(a)=v_5(b),\qquad
\frac{a}{5^{v_5(a)}}\not\equiv
\frac{b}{5^{v_5(b)}}\pmod5.
$$

见 [`same_scale`](Lean/FourteenEdgeScorePair.lean#L53)。必要性来自第一节。充分性有一个更精细的版本。

令 $a=5^n A,\ b=5^n B$，其中 $A,B$ 不被五整除，余数不同。先按第一节在模五下给 $A,B$ 取一个 $w$，使 $J$ 被五整除且 $w$ 仍为单位。设已经有 $J=5^r h$，$r\ge1$。把 $w$ 改成 $w+5^r s$，除去 $5^r$ 后的新读数模五为

$$
h+2ws \pmod5.
$$

因 $2w$ 可逆，下一位可以指定成任意值。指定为零就向上再走一位，最后指定为非零便在此停住。见 [`lift`](Lean/FourteenEdgeScoreLift.lean#L62)、[`arbitrary`](Lean/FourteenEdgeScorePair.lean#L29)。乘回 $5^n$ 后，对于任意 $r\ge1$ 与指定的整数 $u$，都能取得

$$
J(a,b,w)=25^n 5^r(u+5t).
$$

见 [`fixed_scale`](Lean/FourteenEdgeScorePair.lean#L46)。

## 三　对继续证明的约束

这说明一条边的读数可以调得很深，而且不同边可以各调各的。若仍只向每条边索取更高的精度，一般存在性不会因此变简单。真正难选的量是顶点共享的第一非零位。它要同时避开所有相邻点。

一般四色命题已分别归到[固定二十](Lean/FourteenEdgeScoreResult.lean)与[奇数五因子](Lean/FourteenEdgeScoreResult.lean)的逐边形式，见 [`four_iff_twenty`](Lean/FourteenEdgeScoreResult.lean#L73)、[`four_iff_edges`](Lean/FourteenEdgeScoreResult.lean#L69)。因为这些等价对非平面图也成立，不能把它们误读为一般存在性证明。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
