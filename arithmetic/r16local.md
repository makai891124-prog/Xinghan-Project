# 把双重筛法限制到中央窗口，同时保留各阶加性能量

这是一项纸笔推导。它依赖外部工程的中间命题，不能直接套用全区间无分拆定理。所引解析结论及其上游全导子零点结果均作外部输入。没有在本地重建，也没有从题面仅对 N 的因子给出的局部 GRH 推出这些输入。

## 1　要证的窗口版

令 $\vartheta=29/225$，$H(n)=S(n)n/\log^2 n$，S 用 [r15twin](r15twin.md) 含素数 2 的奇异级数。$R_3(n)$ 数 $n/3\le p\le 2n/3$ 且 $p,n-p$ 均为素数的有序位置。存在绝对常数 $c>0$，在下述输入下，对每个固定 $k\ge1$ 和 $\epsilon>0$，充分大 Y 上，任意集合
$$
 A\subset\{n\in[Y,2Y]:2\mid n,\ R_3(n)<cH(n)\}
$$
均满足
$$
 E_k(A)=\#\{a_1+\cdots+a_k=b_1+\cdots+b_k:\ a_i,b_i\in A\}
 \ \ge\ |A|^{2k}Y^{-\vartheta-\epsilon}.                         \tag{1}
$$
允许相同元素多次出现。取 $k=1$，异常中心数至多 $Y^{\vartheta+\epsilon}$。式 (1) 也适用于所有 $j\ge3$ 的合格冻结证书中心的**并集**，因为任一证书都要求 $R_3(n)=0$。对没有非平凡 k 项和碰撞的子集，有 $E_k(A)\le k!|A|^k$，故其大小最多 $(k!)^{1/k}Y^{(\vartheta+\epsilon)/k}$。

此处改进的是中央素数对不足以及冻结证书的例外估计。第十五轮针对纯三因子非空标签、固定八行的 $1/3+\epsilon$ 界没有由此直接改进。$E_k(A)$ 数中心之间的加法碰撞，$E(w)$ 数一个中心内部筛权造成的平方损失。

## 2　用到哪些外部输入

依据 Droll 的 [Hexagon 预印本 v1](https://hexagonmath.org/pdf/2611.01394v1#page=19) 第 5、6、8、9 节及 [goldbach-frontier](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier) 配套代码。

1. 在尺度 X 上，两侧分别为 $(X/4,X/2]$ 和 $(X/2,X]$。原平滑梯形截断在距离各自端点至少 $X/1000$ 时等于 1。按 [定理 8.7 第一步](https://hexagonmath.org/pdf/2611.01394v1#page=36) 的有限表及边界补偿，取同一组有限个分支 i，实系数 $\alpha_i$，指定左侧或右侧作为分解端，另一侧为整体端。分解端在梯形平台内的权记 $W_i$，整体端的权和轮廓记 $V_i,\rho_i$。权都逐点为 $O(\log X)$，系数与常数固定。相应平均值记 $u_i,v_i$。边界扣费后
$$
                         \sum_i\alpha_i u_i v_i\ge b>0.
$$
这是 [guarded_coefficients](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/main/lean/Goldbach/DoubleSieve6GapModel.lean) 的表格命题。保持同样的表、网格与补偿项。任意两个在各自梯形平台内的整数 $p,q$，若不同时为素数，则物理侧 $\sum_i\alpha_i W_i(\text{分解端})V_i(\text{整体端})\le0$。这里用 [guarded_physicalComparison 的逐点证明](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/main/lean/Goldbach/DoubleSieve6GapGuard.lean)，最后一步所用的 hOff 只排除这一对同时为素数。对同为素数的情况只用绝对值 $O(\log^2 X)$。
2. 设 $Q=\lfloor X^{1/30}\rfloor$，$g_Q$ 为 [r15shift](r15shift.md) 的 Ramanujan 模型。按 [命题 8.4、8.6](https://hexagonmath.org/pdf/2611.01394v1#page=33)，$\rho_i$ 在平台上等于 $v_i+O(1/\log X)$，变差一致有界。分解端权可以裁成任意子区间 D，记 $W_{i,D}=1_D W_i$，满足子区间均值 (8.10)、进度类估计 (8.11)，以及 $1<d\le Q$ 时非互素项为零。整体端仍使用原来的 $V_i,\rho_i$，没有增加跳跃。
3. 令 $f_i=V_i-\rho_i g_Q$，在 $[1,2X]$ 上定义，在该区间外置零（即使 $V_i$ 为零也照常扣模型）。固定 $\vartheta<a<1/6$ 和 k。按 [命题 5.1(1)](https://hexagonmath.org/pdf/2611.01394v1#page=19)，只要非空 $B\subset[X,2X]$ 满足 $M_k(B)=|B|^{2k}/E_k(B)\ge X^a$，就有
$$
 \int_{\mathbb T} |\widehat W_{i,D}\,\widehat f_i\,\widehat{1_B}|\ =o(X|B|).   \tag{2}
$$
理由是 8.4(3) 的低频输入独立于集合，8.6(2) 给出固定 k 下对子区间统一的分解端输入。参数取外部定理 9.2 论证中的公共选择。这里采用印刷版 5.1(1) 对一般 B 的量词。[原 Lean 包装](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/main/lean/Goldbach/DoubleSieve6AnalyticEnergy.lean) 的 EnergyTarget 额外要求落在全局零分拆集合中，不能直接调用其封装结果。[分支代码](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/main/lean/Goldbach/DoubleSieve6AnalyticEnergyBranch.lean) 和 [窄区间代码](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/main/lean/Goldbach/DoubleSieve6AnalyticEnergyPieces.lean) 只作交叉核对。

## 3　不同分支只裁分解端

取 $X=100t$，$d=n-X$，$0\le d\le X/\log^4 X$，n 为偶数。令
$$
 I=[40t,48t)\cap\mathbb Z,\qquad J=(52t,60t]\cap\mathbb Z.
$$
左分解的分支只保留 $p\in I$。右分解的分支只保留 $q\in J$。写 $q=n-p$ 时，后一个条件恰好是 $p\in I+d$。两种情况下 p、q 都在梯形平台内，也都在中央窗口。不将区间端点依照每个 n 重新设定。令 $D_i$ 为实际保留的 I 或 J，写
$$
 P(n)=\sum_i\alpha_i(W_{i,D_i}*V_i)(n),\qquad
 T(n)=\sum_i\alpha_i(W_{i,D_i}*(\rho_i g_Q))(n).
$$
P 中把全部右分解的和移回 I，至多损失 $2d$ 个位置乘每个位置的统一上界。因此有固定 $C\ge1$ 使
$$
          P(n)\le C\log^2 X\,[R_3(n)+2d].                       \tag{3}
$$
[BandMove](lean/BandMove.lean) 和 [BandGap](lean/BandGap.lean) 核验区间、反射、端点、逐点估计到 (3) 的求和以及接入冻结证书后的有限归约。

用 [引理 6.8](https://hexagonmath.org/pdf/2611.01394v1#page=25) 逐项算模型，先按有界变差的轮廓做同余平均，类别误差为 $O(Q\log^2 X\, X^{1-\vartheta/2+\nu})=o(X)$，因 $\nu$ 可取足够小。再用子区间均值、Abel 求和及轮廓的一致逼近，每项为
$$
 S_Q(n)\big[8t\,u_i v_i+O(X/\log X)\big]+o(X).
$$
这里两种 D 的长度恰好相等，反射后的整体端始终在平台上。$S_Q$ 为截断奇异级数。由 [r14edge](r14edge.md) 相同的乘积界，$|S_Q(n)-S(n)|\ll Q^{-1/2}X^{o(1)}$，偶数上 $S(n)$ 有绝对正常数下界。因此
$$
              T(n)\ge (b/25) X S(n) .                            \tag{4}
$$
在 (3) 中先固定足够小的 $c>0$，利用 $n\le1.01X$、$\log n\ge\log X$ 和 $d\le X/\log^4 X$。只要 $R_3(n)<cH(n)$，则 $P(n)-T(n)\le-c'X$，其中 $c'>0$ 固定。这里 c 不依赖 k 与 a，表和逐点符号界先于谱参数固定。

## 4　任意阶与倍长覆盖

在同一小段中取符合这个低计数条件的中心的任意非空子集 B。假如 $M_k(B)\ge X^a$，在 B 上求和，用 Fourier 反演和 (2)，得到
$$
 c'X|B|\le\left|\sum_{n\in B}(P(n)-T(n))\right|
 \le\sum_i|\alpha_i|\int_{\mathbb T}
       |\widehat W_{i,D_i}\,\widehat f_i\,\widehat{1_B}|=o(X|B|).
$$
矛盾。故 $E_k(B)>|B|^{2k}X^{-a}$。用公差 $100\lfloor Y/(500\log^4(2Y))\rfloor$ 从 $100\lfloor Y/100\rfloor$ 开始选取基准 X，直到覆盖 $[Y,2Y]$。充分大 Y 时公差为正且至多 $X/\log^4 X$，所需段数 $O(\log^4 Y)$。在 A 中取含成员最多的一段。由集合包含下加性能量的单调性，取 $a<\vartheta+\epsilon$ 即可用余下的幂吸收 $(O(\log^4 Y))^{2k}$ 与常数，得到 (1)。这项推导不能直接把 k 取为任意随 Y 增长的函数。

原指数 $29/225$ 的数值来自上述外部输入。这里固定两端不同的分解区间，估计错位而保留全部整体权，借此将同一谱估计用于中央窗口及低表示数。无论该例外幂多小，仍然不能排除无界稀疏的合格证书。

