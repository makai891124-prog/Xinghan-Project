# 只保留每张面的正负号，两个输入该放在哪里

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [局部标架](frame-fields.md) · [一位判据](binary-field.md) · [圈边的等价类](port-pairs.md) · [动手选面](two-units.html) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

如果把颜色拿走，只允许一张三角面向邻居报一个正负号，我们仍能问一个精确的问题。哪些局部报告真能同时来自一张图？

先区分两种报告。[标架篇](frame-fields.md)里测的是三个边方向的循环次序，整体改名至多同时反号。这里把四个颜色放在**指定的模四圆周**上，读一周的整数和。改变这套排列，面和可以只在一部分面上变号。保留面和也不强迫所有顶点颜色相同。[九点图](nine-signs.md)可以直接看见这两件事的区别。

## 一　把边上的三个数收回来

仍用[一般归约](real-reduction.md)中的删点圆盘。轮心删去，五个邻点按面表方向依次为 $P,Q,R,S,T$。把四种颜色编入 $0,1,2,3$，给点 $x$ 的数记作 $p_x$。在有向边上写

$$
W_{xy}=((p_y-p_x)\bmod 4)-2 .
$$

余数取 $0,1,2,3$。相邻颜色不同，故 $W$ 只能为 $-1,0,1$，反向变号。一张三角面按表定方向走一周，和 $Q_f$ 模四为二，绝对值不超过三，只能等于 $+2$ 或 $-2$。正面恰有两条 $+1$ 和一条零边，负面同理。见 [`measure`](Lean/FourteenSquareStepEncode.lean#L69)。

反过来，给实际边这样一份反对称三值表，只要每张面都满足上述和的条件，加回二后在每张面的和都被四整除。用[圆盘积分](local-integrals.md)恢复点的余数。原边表逐边原样恢复，相邻点没有同色。见 [`decode`](Lean/FourteenSquareStepDecode.lean#L31)。

给五圈上某一个点相邻的两条圈边各写 $+1$，其余写零，称为两个相邻输入。还原后，那一个点的奇偶和其余四个点相反。中心用与它同奇偶的另一个余数。若先有完整着色，按[一位判据](binary-field.md)把五圈上只用一次的颜色和中心色放在同一奇偶侧，恰好有两条相邻的非零边。绕圈的整数和模四为二，二者必须同号，必要时整表反号。见 [`same_sign`](Lean/FourteenSquareStepRim.lean#L66) 和 [`equivalence`](Lean/FourteenSquareStepResult.lean#L87)。

## 二　把边表也收走

现在只给每张面写 $Q_f=\pm2$。选两条相邻圈边作为输入。取任意一批面 $A$，可以有洞，可以有互不连通的几块。令

- $M(A)$ 是选中面上的 $Q_f$ 之和。
- $c(A)$ 是恰有一侧在 $A$ 的**内边**数。五圈边不计入。
- $b(A)$ 是两条输入中有几条贴着 $A$。

**面和与这两个输入能同时还原成一张真实的边表，当且仅当**

$$
M(\text{全盘})=2,\qquad |M(A)-b(A)|\le c(A)\quad\text{对所有 }A.
$$

见 [`precise`](Lean/FourteenPortFieldResult.lean#L57)。在每一个归约圆盘上能找到这样的面和与两个相邻输入，等价于项目的一般四色命题，见 [`four_iff_cuts`](Lean/FourteenPortFieldResult.lean#L90)。**这仍是等价归约。还没有证明每张圆盘都存在合适的选择。**

正向只需相加。两张选中面之间共用边的两份读数相消。外圈贡献 $b(A)$，每条内割边至多承担一个单位。见 [`field`](Lean/FourteenFaceCutsSum.lean#L75)。若全盘等式成立，只检查 $M(A)-b(A)\le c(A)$ 就够，补集给出另一侧。见 [`absolute`](Lean/FourteenFaceCutsOther.lean#L74)。

## 三　逆向只需逐边用容斥

记 $d(A)=M(A)-b(A)$。这个量满足精确的容斥等式。割边数满足

$$
c(A\cap B)+c(A\cup B)\le c(A)+c(B).
$$

每条边分别成立，加起来仍成立，见 [`uncross`](Lean/FourteenUnitCutsBasic.lean#L68)。下述证明同样适用于一般整数请求，只要请求满足容斥、补集变号，并且不超过每个割的容量。

暂时取掉一条内边 $e$，剩余容量记为 $c'$。

1. 若所有 $d(A)\le c'(A)$，给 $e$ 写零。
2. 否则有区域 $A$ 满足 $d(A)=c'(A)+1$。它必沿 $e$ 分开两侧。按它所需方向写满一个单位，扣除这个贡献。
3. 同向要求的区域已经得到一个单位。不分开两侧的区域不受影响。唯一要核对的是反向的 $B$，因为扣除负贡献相当于给 $B$ 的请求加一。

$A\cap B$ 与 $A\cup B$ 都不沿 $e$ 分开两侧。于是

$$
d(A)+d(B)=d(A\cap B)+d(A\cup B)
\le c'(A\cap B)+c'(A\cup B)\le c'(A)+c'(B).
$$

所以 $d(B)+1\le c'(B)$。这一步见 [`opposite`](Lean/FourteenUnitCutsStep.lean#L50)、[`reduce`](Lean/FourteenUnitCutsStep.lean#L62)。一直做下去，内边全部移走时，剩余请求和它的相反数都至多为零，故全为零。把各步记录按原位置装回去就得到一份全图共用的解。见 [`enough`](Lean/FourteenUnitCutsResult.lean#L59)。

形式化里，一批面以其原有向边是否入选来读，且同一面的三个位置必须一起选。[`one_region`](Lean/FourteenFaceCutsOne.lean#L44) 和 [`one_mass`](Lean/FourteenFaceCutsOne.lean#L68) 保证能单独取出每一张原面。[`lift`](Lean/FourteenFaceCutsResult.lean#L48) 最终证明每张面都恰好得到其指定整数。容斥在这里实际决定了怎样定一条边的方向，不能由此推出符号总是选得出来。

## 四　与已有数学的关系

在闭合三次图上，用 $\pm2$ 的平衡赋值和所有割的不等式表达可三边着色，已有 Bondy 和 Jaeger 的工作。可参见 [Jaeger 对 Bondy 结果的说明](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Jaeger2.pdf#page=6)及[平衡赋值定理的另一份陈述](https://arxiv.org/pdf/1306.5645#page=3)。这里把对象落实为带五条指定圈边的原三角面表，明确两个输入和符号固定时的量词。Lean 中逐边给出了容量判据的证明，没有导入上述结论，也没有把平衡赋值思想当成新发现。

下一篇只用区域的交与并，检验一份面和之下到底哪些圈边可以互相搭配。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
