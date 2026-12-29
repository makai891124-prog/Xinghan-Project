# 证明路线与尚缺的平面输入

[初学者入口](README.md) · [续篇，时刻与秩](CLOCK.md) · [声明与公理审计](SeamAudit.lean) · [实例](results.json) · [相关的旧读数](../../../four-color/marked/signals.md)

## 1　两种加法与同一张表

取 $K=\mathbb F_4$，非零色集 $C=K^\times=\{1,\omega,\omega^2\}$，$\omega^2+\omega+1=0$。在 [SeamWords](SeamWords.lean) 中，`Palette K` 给出非零元素的一个编号，`standard` 在 `GaloisField 2 2` 上实现。编号的次序不会影响证明。颜色相加在特征二的域里进行，**圆点数相加则按模三的指数相加**，统计费用时取 $0,1,2$ 这三个非负整数代表。

[SeamGraph](SeamGraph.lean) 用关联双射编码有 $k$ 条外线、$m$ 条内线的一侧 $s$。每个顶点恰有三个槽，每条外线占一个槽，每条内线占两个槽。赋值 $(x,y)\in C^k\times C^m$ 合法，记作 $P_s(x,y)$，当且仅当各顶点颜色互异。由于 $a+b+c=0$ 等价于三色互异，逐顶点相加抵消所有内线，得 $\sum_i x_i=0$。令

$$
S_k=\{x\in C^k:\sum_i x_i=0\},\qquad
X_d(x)=\prod_i x_i^{d_i},\qquad
\tau(x)=\prod_i x_i,\qquad
|d|=\sum_i d_i .
$$

固定内部圆点 $a$，一侧的响应为 $L_a(x)=\sum_y [P_s(x,y)]X_a(y)$。对侧为 $R_b(x)$。两个半图只按**同一**个词 $x$ 的相同下标拼合。要换接头次序，先显式置换词，再计算

$$
M_d(f)=\sum_{x\in C^k} f(x)X_d(x),\qquad
Z(a,b,d)=M_d(L_a R_b).
$$

闭合时这个有限和对应星汉已有的乘积泡沫 $G\times S^1$ 在 $(E_1,E_2,E_3)=(0,0,1)$ 的[形变读数](../../../four-color/marked/branch-proof.md)。Khovanov 与 Robert 的[泡沫求值论文，定理 2.17](https://arxiv.org/pdf/1808.09662#page=13)给出相关多项式性背景。本目录从显示的有限和起步，未在 Lean 构造一般泡沫范畴或证明瞬子同调与组合泡沫同调同构。

## 2　固定两侧，多少次提问足够

[SeamDual](SeamDual.lean) 先算 $\sum_{a\in C}a^r$。三整除 $r$ 时为 1，否则为 0。于是

$$
\sum_x \tau(x) X_d(x) X_{2-e}(x)=[d=e].
$$

矩阵与其逆交换顺序仍得单位阵，故
$\sum_d\tau(x)X_{2-d}(x)X_d(y)=[x=y]$。这给全表精确反演。但平衡表一定有很多位置为零，能否无损地少问？

[SeamBasis](SeamBasis.lean) 的筛法只看指数，空串保留。非空串 $(i,d)$ 保留当且仅当 $i=0$ 且 $2-d$ 被舍弃。减法逐位进行。删去平衡词第一位，得到 $C^{k-1}\setminus S_{k-1}$ 上的一个词，反过来第一位只能是余下各色之和。这同时解释了[数量递推](SeamSize.lean)和为什么对偶会交换“保留”和“舍弃”。

`two_directions` 同时归纳两个断言。其一，在任何按模三分组、组内对更小费用封闭的范围内，保留项全灭就使范围内所有读数全灭。其二，对偶的线性关系可从高费用向下剔除。关键是 [SeamLift](SeamLift.lean) 中乘一次颜色只使一位指数前进一格，费用最多增一，回绕时恰少三。`prune` 因而保留最低费用，连费用模三的类别也可保留。

保留项数 $s_0=1,\ s_{k+1}=3^k-s_k$，即 $s_k=(3^k+3(-1)^k)/4=|S_k|$。`tomography` 给出从平衡表到这些读数的双射。[SeamMinimum](SeamMinimum.lean) 允许测试者换掉整份清单，甚至用更昂贵的项。若仍要对任意平衡表判定指定范围是否全零，清单长度不能低于该范围的保留项数。这里讨论预先固定的一张测试清单。

当 $k\ge3$，保留串的唯一最高费用项为 $(0,1,2,\ldots,2)$。由 [SeamBound](SeamBound.lean) 与 [SeamSharp](SeamSharp.lean)，

$$
\exists x\ L_a(x)R_b(x)\ne0
\quad\Longleftrightarrow\quad
\exists d\text{ 保留},\ |d|\le 2k-3,\ Z(a,b,d)\ne0 .
$$

低于 $2k-3$ 的项全灭，当且仅当 $f$ 是 $[x\in S_k]\tau(x)$ 的标量倍数。一个非零表只要漏掉一个平衡词，就能再省至少一点。

## 3　最高门槛在三价构造中可以达到

[SeamRung](SeamRung.lean)、[SeamLadder](SeamLadder.lean)、[SeamGate](SeamGate.lean) 从一条两端开口的线开始。分裂第一条外线，随后分别在 $23,12,23,12$ 两道之间加横档，共增加九个三价顶点。中间两档使用带点权重。若两条旧线为 $u,v$，新线为 $a,b$，中线只能取 $a+u=b+v\ne0$。每次横档把可能的旧色精确求和。四档将任意形为 $g(u+v)$ 的表变成 $abc\,g(a+b+c)$。

[SeamInside](SeamInside.lean) 利用三色之积为一，把输出端幂次移回旧线和横档。[SeamProgram](SeamProgram.lean) 逐层得到 `program_on`，同一 $9(k-2)$ 顶点的结构只改内点，就能实现任意 $[x\in S_k]X_d(x)$。左右取全零、全一程序，逐项相乘恰为上一节的极端表，故界可达。

[SeamRank](SeamRank.lean) 再考察两侧都跑过所有保留程序的配对矩阵 $H$。若某种精确算法对每对程序写出
$H(d,e)=\sum_{j=1}^{r} A_j(d) B_j(e)$，那么 $r\ge s_k$，按平衡词分项就能取等。证明把 $H$ 左核中的向量译回一张表，由读数完备性迫使它为零。结论只涉及这种分离求和，不排除其他精确算法或对特殊图更快的计算。

`StripNet` 在 Lean 形式化了逐档定义、顶点计数和代数合成。[strips.py](strips.py) 另把它展开成边号三元组、旋转系统和真正的逐顶点收缩。尚未在 Lean 证明 Python 编译器与 `StripNet` 的逐图等价，也未形式化任意平面嵌入的约旦分离定理。程序的球面检查和整族代数命题分开列出。

## 4　空面为何把 $2k-3$ 降成 $k$

对给定的外线次序 $x_1,\ldots,x_k$，取非零起点 $q$，沿边更新 $q\gets q+x_i$。要求每一步非零且最后回到起点。[SeamRoute](SeamRoute.lean) 的 `OnFace` 要求表中每个非零位置都存在这样的走法。它比平衡更强。

[SeamCollapse](SeamCollapse.lean) 假设所有费用至多 $k$ 的读数为零。把相邻两色 $a,b$ 合并成非零的 $c=a+b$，权重乘 $c$ 后，短表的费用至多 $k-1$ 的读数也都为零。乘上 $c$ 使 $a=b$ 的退化情形自动消失。对短表归纳得到 $f(a,b,x)=f(b,a,x)$。沿环换起点就可以交换任意相邻两项。$k\ge4$ 时，非恒定词里必有重复的 $a$ 和另一个 $b$，可以把 $a,b,a$ 放在最前。前缀和 $0,a,a+b,b$ 走遍整个域，任何起点都必撞上零。余下的恒定词用三个一位测试消去。三口基例来自上一节的通用界。[SeamFace](SeamFace.lean) 中的 `face_bound` 对任意有此支撑的表成立。

反过来，一侧用无点空环，另一侧取全二程序。此时 $f$ 是允许起点数的奇偶乘 $\tau^2$。[SeamTrace](SeamTrace.lean) 和 [SeamSpectrum](SeamSpectrum.lean) 把矩阵换到 $x^2,1,x$ 基。每次非零转移满足整数等式 $i+1=j+d$，没有中央到中央的转移。沿闭路相加只可能 $|d|=k$。取 $(0,2,1,\ldots,1)$ 有一条留下的闭路，读数为 1。[SeamFaceTop](SeamFaceTop.lean) 同时证明上界与可达性。此处的整数等式来自这个具体的基变换。


## 5　移动接头与同时读出

给第 $i$ 口乘一次颜色，定义 $T_i f(x)=x_i f(x)$。[SeamOperators](SeamOperators.lean) 给出

$$
T_iT_j=T_jT_i,\quad T_i^3=I,\quad M_d(T_i f)=M_{d+e_i}(f),\quad
\Pi_x f(y)=\prod_i(1+(x_i+y_i)^3)f(y)=[x=y]f(x).
$$

最后一式是精确投影。`spectral` 把它写成有限个乘色操作的线性组合。以 $x_i$ 为全部特征值的共同特征空间只留 $x$ 这一个位置。可交换性本身没有保证某个特定空间非零。

对固定半图 $s$，记 $A_s=\{x:\exists y,\ P_s(x,y)\}$ 和
$V_s=\operatorname{span}_K\{X_d L_a:a,d\text{ 任取}\}$。
[SeamSupports](SeamSupports.lean)、[SeamOrbit](SeamOrbit.lean) 证明

$$
V_s=K^{A_s}\ \text{按零延拓到}\ K^{C^k},\qquad
\dim(V_s\cap V_t)=|A_s\cap A_t|,\qquad
\dim V_s+\dim V_t\le s_k+|A_s\cap A_t|.
$$

确实，若 $x$ 能接进去，内线反演保证某个 $L_a(x)\ne0$，再用投影和标量除法得到该坐标的单位向量。反向包含直接由定义。于是两秩之和严格大于 $s_k$ 能推出存在非零读数。等于 $s_k$ 时仍要知道两侧坐标的对应关系。

**五口的等号陷阱。** 空五边形有 30 个可接入的词。两边按圆周次序对接，交集有 30 个。另一侧按 $i\mapsto 2i\bmod 5$ 重排，两个秩仍各为 30，交集却为空。五口平衡词只有“三、 一、 一”一种重数形式。把稀有色放相邻或隔开，用前缀和就能区分。错接得到彼得森图的经典表示，不能用作平面反例。程序同时验证了这两块支撑构成 $S_5$ 的不交分割。Dvořák 与 Lidický 在[平面图着色计数锥，特别是引理 7](https://arxiv.org/pdf/1907.04066#page=6)研究了五口处的实数计数障碍。实数计数、可延拓支撑和特征二带点和需要分别处理。

## 6　双控制的量词

当两侧内点也可改变时，把内线色 $y,z$ 暂时固定。令
$F_{y,z}(x)=[P_s(x,y)\land P_t(x,z)]$。在 [SeamFibre](SeamFibre.lean) 展开并交换有限和，得

$$
Z(a,b,d)=\sum_{y,z}X_a(y)X_b(z) M_d(F_{y,z}).
$$

对两片内线分别反演，因此**对每个固定的 $d$**，

$$
\exists a,b\ Z(a,b,d)\ne0\quad\Longleftrightarrow\quad
\exists y,z\ M_d(F_{y,z})\ne0.
$$

特别地，$d=0$ 恰好要求有一对内线实现，留下奇数个共同的边界词。这个“恰好”很重要，固定 $a,b$ 并不等于固定 $y,z$。

只画接缝边，顶点取它们在左、右两侧的原端点。取一组边 $B$，使删去它们后剩下森林。`Side.breaks` 用“每个非空边子集有叶子”精确定义，允许平行边。得到两种强度不同的结论。

**保留每个现有读数。** 对两侧顶点分别选势 $r_v,u_w\in\mathbb Z/3$。每条内线的指数加上两端势之和，接缝线 $i=vw$ 的指数变成 $d_i+r_v+u_w$。由于顶点三色乘积为 1，每一份合法赋值的权重原封不动。反复去叶子再回填，能使 $B$ 以外的指数全为零。[SeamPush](SeamPush.lean)、[SeamTransport](SeamTransport.lean) 给出

$$
\forall d\ \exists l,r,e,\quad \operatorname{supp}(e)\subset B,\quad
\forall a,b,\ Z(a+l,b+r,e)=Z(a,b,d).
$$

$l,r$ 是内线的改变量，选择先于 $a,b$。接缝无环时 $e=0$。如果一侧任意两条外线不碰同一顶点，`internal_rank` 进一步给出仅靠内部点的响应就张成 $V_s$。这与第 2 节的尖锐例子相容，因为内点已经改变。

**只保留非零存在性。** 若共同着色存在，[SeamPeel](SeamPeel.lean) 说明固定内线色后，$B$ 上的颜色能确定其余颜色。两个可能的词若仍有差别，取相异位置组成的子图，其叶子会迫使第三色也相同，矛盾。一般每个确定坐标最多花两点即可投影。若该边有一个端点还接着内线，这一处至多有两种候选色。用一次式 $X+c$ 杀掉不想要的候选 $c$ 就够。乘出这些一次式或二次式，有一个单项式读数必不为零。[SeamPin](SeamPin.lean)、[SeamFeedback](SeamFeedback.lean) 证明可以在 $B$ 外全部空白，并让每条这样有内线相接的保留边至多一个点。用反演转回某个 $a,b$。此处没有给出对所有 $a,b$ 同时保持数值的更低上限。

与[早先固定完美匹配的环方法](../../../four-color/marked/mirror-proof.md)相比，当前输入可以是任意两片，接缝可有分叉。`transport.py` 先沿生成森林算势，再独立收缩每片验证等式。它不需要着色输入。

## 7　同一份整数实现通过所有切口

以下用带固定扭转的 $W_s(a,d)=M_d(\tau^2 L_a)$，与一般拼接式 $Z$ 的约定分开。闭网时没有外线，扭转自动消失。

[SeamPhase](SeamPhase.lean) 把每个顶点的合法性指示函数写成六项。每项给三个槽分配 $-1,0,1$ 的一个排列 $\sigma$，局部幂取 $\sigma+3$。因为 $x^3=1$，这也就是三列 $x^2,1,x$。三色互异时的行列式为 1，重复时为零，特征二让所有排列符号相同。把每条线依次求和，[SeamContraction](SeamContraction.lean) 与 [SeamCurrent](SeamCurrent.lean) 得到每个幸存项的约束

$$
\sigma_i=1-d_i,\qquad
\sigma_{e,L}+\sigma_{e,R}+a_e=3h_e,\quad h_e\in\{0,1\},\qquad
|a|+|d|=k+3\sum_e h_e .
$$

$d_i,a_e$ 取 $0,1,2$。外线必须是整数等式，内线只能跳 0 或 3，$a_e=0$ 时不能跳 3。各顶点三符号之和为零，对任一顶点集 $U$ 求和得

$$
\sum_{i\text{ 触及 }U}(1-d_i)+
\sum_{e\text{ 全在 }U}(3h_e-a_e)+
\sum_{e\text{ 横跨 }U}\sigma_{e,U}=0 .
$$

前两项合计的绝对值不超过横跨的内线条数。[SeamCut](SeamCut.lean) 的 `all_cuts` 从非零出发，先选**同一个**排列族，再对所有 $U$ 断言等式和界。它没有为每道切口另换一次见证。

### 从存在一个排列到留下奇数个布局

只记每个顶点哪一个槽取 0，称为布局。其余两个槽符号相反。无点内线把两个非零端点的符号固定为相反。带点内线把相接的非零端点分别锁定。若同一布局有两种完成方式，取它们符号互反的顶点集，在该布局的**每一种**完成上同步翻转，得到无不动点的对合。因此只有恰有一种完成的布局对奇偶有贡献。

[SeamOrientation](SeamOrientation.lean)、[SeamRigid](SeamRigid.lean) 与 [SeamFree](SeamFree.lean) 给出了翻转和反向刻画。`joint_witness` 把唯一朝向、整数预算、所有切口约束合在同一项上。

[SeamGauge](SeamGauge.lean) 和 [SeamClean](SeamClean.lean) 处理闭网。若一个顶点有空边且三指数没有用齐，三条边共同加一个余数，使它们都非空。此步严格减少全图空边数，不增加任何新空边。相邻调整可能让已经检查过的某个三元组再次需要检查，因此程序反复扫描。终态每个顶点要么全有点，要么三指数互异。在这种标记下，空边互不相邻，翻转集要求一个顶点有两条空边，故不存在。于是

$$
\text{存在合法三边着色}\quad\Longleftrightarrow\quad
\exists\text{这种标记，使可行布局数为奇数}.
$$

四面体全放一个点，六个布局都刚性，结果为零。按 [currents.py](currents.py) 的边号改成 $(2,1,1,1,2,2)$，得到五个刚性布局，结果为一。所有守恒律都只约束每一项，不会自动把六变成五。`blind` 的有限预算耗尽只返回 `inconclusive`，不会当成无解。Lean 的 `Side` 可表述自环与重边，Python 旋转系统要求同一顶点的三个边名不同。

## 8　哪些技术真的接上了

- **四角双切口。** [gln 的 RowCut](replay/README.md) 用横、竖两种求和次序处理同一个四角网。星汉已有的 [GlnObservationToolkit](../gln_observation_toolkit/README.md) 在 Mathlib 中独立提取相关定理。[SeamSquare](SeamSquare.lean) 直接调用 `rowCut_horizontal_eq_vertical` 和 `rowCut_factorization`，四角的外部电荷各自能拆成相邻两线贡献时，每条内线被算两次而消失。因此横切得到平衡表，竖切中可做同一批有界读数。导入模块和适用条件可在 `two_cuts` 逐项检查。
- **函子性论文的启发。** Jihao Liu 的 [Global Langlands Reciprocity and Functoriality over Function Fields，v2](https://jihaoliu.org/abs/2612.0205v2/)，第 13 节第 165 页起讨论在给定条件下移动 Hecke 作用的支点，第 16 节第 232、241 页涉及检测与支点操作的合成，第 388 页使用可交换算子与共同特征空间。我们从中抽出一个问题，哪些独立操作能精确隔离同一位置？第 5 节在有限表上重新定义操作并直接证明了答案。这些乘色算子已经对角化，不存在需要处理的非平凡幂零部分。这里没有把 Hecke 算子认同为圆点，也没有调用该文的互反律结论。函数域论文和 `gln` 的数域工程应分别核对。[v1](https://jihaoliu.org/abs/2612.0205v1/) 与 v2 编号会重复，引用定理时要核对版本和公式。
- **新附录能给什么。** [余特征与权滤过](../hc_cocharacter_apartment/README.md)提示按费用逐层看秩，`two_directions` 只用有限域正交和，未把实数或非阿基米德极限当成有限域读数。[零和超盒](../ring_threshold_zero_sum/README.md)的输出是满足区间要求的实向量，实际方向还需要取离散值、在同一边上匹配，并在最后数奇偶。四面体的六种布局甚至逐一满足整数约束，说明单凭这样的可行性还不够。

## 9　下一步可证伪的问题

设 $t$ 是平面五口外片，接口按面上的圆周次序给定，封上真五边形 $s$ 得到无桥平面三价网。在已知 $A_t$ 非空时，怎样只用平面约束排除 $A_t\subseteq S_5\setminus A_s$？若能把每一对单色位置可交换的路径和**全部**内点算子同时控制，才有希望排除这个错位。仅有 $V_t$ 的维数不够。还须说明为什么选到的外片可实现，并完整处理其他可约情形，才能把五口命题用于全图归纳。

目前没有证明上述普遍排除，也没有给出比完整求和在任意输入上都更快的算法。可检查的产物是精确恒等式、上下界、守恒与反演，以及对已有技巧能力边界的例子。
