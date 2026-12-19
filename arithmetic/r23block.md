# 不关闭任何列，压缩可能破坏下界的方向

## 1　不再对列作随机选择

沿用[分层稿](r23thin.md)的 $H,L,\beta,Z$ 和第 2 节的余行集。记余行数为 R。$R\asymp H$。每个 d 在该行集上的列向量除以 $\sqrt{m_d}$ 得 $u_d$，也包括常数 $u_1=\mathbf1/\sqrt R$。所有有命中的合法列构成 I，G 为其 Gram 矩阵，实对称且半正定。这里保留恒为 1 的坐标，不把它投掉。

设 $A_{\rm core}$ 是这批行上**所有合法权**的最小能量。以 $e$ 表示常数坐标的单位向量，有
$$
 A_{\rm core}=R\min_{e^\top x=1} x^\top Gx,\qquad
 A_{\rm core}\ge b\quad\Longleftrightarrow\quad G-(b/R)ee^\top\succeq0 .        \tag{1}
$$
$w_d=x_d\sqrt{R/m_d}$，未命中列任意赋权。第二式对 $e^\top x\ne0$ 用齐次性，等于零时由 G 半正定直接成立。真实活跃行还包含这些行之外的贡献，所以 $A_{\rm all}\ge A_{\rm core}$。本稿所有“等价”只针对余行的最小值，不是说 $A_{\rm all}=A_{\rm core}$。

**逐中心结果。** 存在固定 $\gamma>0$ 和分解
$$
 G=J-YY^\top,\qquad \tfrac12 I\preceq J\preceq C I,\qquad
 Y\text{ 的列数 }r\ll N^{1/2-\beta-\gamma}/L .                         \tag{2}
$$
这里单位矩阵与指标集 I 可凭上下文区分。其中特别有 $1/2-\beta-\gamma<1/3$。取 $b\ge0$，将 $Y$ 右边添一列 $\sqrt{b/R}\,e$ 得 $Y_b$，则
$$
        A_{\rm core}\ge b\quad\Longleftrightarrow\quad
                  I_{r+1}-Y_b^\top J^{-1}Y_b\succeq0 .                   \tag{3}
$$
这把可能病态的部分限制到小得多的矩阵。仍要从大矩阵找出方向和计算 $J^{-1}$ 的作用，未证明一个低于读取原数据耗时的算法。式 (2) 中的 r 是上界。若实际有用列数本来更少，可直接用原矩阵。

## 2　大公共素因子为什么可以整体留下

写 $t_0=1/2-\beta$。先取充分小的固定 $\gamma>0$，使 $a=t_0-\gamma>1/4$。把 G 分为
$$
                       G=I+S+F .
$$
对角以外，若两个列号有共同素因子 $p>N^a$，放入 S，其余放入 F。两个矩阵都置零对角。S 是互不交叠的块，因为一个列号不可能同时有两枚这么大的素因子。给定 p，其块至多含单素数 p 和 $pq$，其中
$$
                     Z\le q\le\sqrt N/p\le N^{\beta+\gamma}.
$$
单素数一列可能单独成块。由分层稿式 (3) 和实测命中下界，
$$
       |\langle u_p,u_{pq}\rangle|^2\ll1/q,\qquad
       |\langle u_{pq},u_{pr}\rangle|^2\ll1/(qr) \quad(q\ne r).
$$
第二式用 $pqr\le N/p<N^{3/4}$。故每块的 Frobenius 范数平方
$$
       \ll W+W^2,\qquad W=\sum_{Z\le q\le N^{\beta+\gamma},\ q\ {\rm prime}} 1/q
                   \le\log(1+\gamma/\beta)+o(1).
$$
所有隐常数与 $\gamma$ 无关。选 $\gamma$ 使各块算子范数均至多 $1/4$，就有 $\|S\|\le1/4$。这里不累加块数。即使某些大列本身很常见，它们能共享的另一枚素因子已被压在非常窄的价格带内。

## 3　其他相关性的平方和

若 $(d,f)=1$，共同命中数不超过 $N/(df)$，故 $\gamma_{df}^2\ll L^4/(df)$，其中 $\gamma_{df}=\langle u_d,u_f\rangle$。由 $\sum_{d\in I}1/d\ll1$ 知所有互素项总和 $O(L^4)$。不必删掉接近平方根的列。

剩下的 F 元素共同含一枚 $p\le N^a$。写 $d=pi,f=pj$，i,j 可以有一个为 1，否则都是不同素数。此时最小公倍数 $pij\le N/p\le N^{1-\beta}<N^{5/6}$。仍由上筛及实测下界，$\gamma_{df}^2\ll1/(ij)$。每个 p 对平方和的贡献 $O(1)$，因为允许的 i,j 从 Z 起，且不超过 $N^{1/3}$。因此
$$
                \sum_{d,f\in I} F_{df}^2\ll L^4+\pi(N^a)\ll N^a/L .       \tag{4}
$$
这一步允许 G 中含常数，因为它与各列均互素。选择 F 的全部特征值 $\lambda<-1/4$，对每条相应单位正交方向 v 取列 $\sqrt{-\lambda}\,v$，构成 Y。由 (4) 它们的数目满足 (2)。$F+YY^\top$ 的最小特征值至少为 $-1/4$。加 $I+S$ 即得 J 的下界。又由分层稿 (6)，$\|G\|\le K+1$，所以 $\|F\|\le K+1+1+1/4$，可取 $C=2K+5$。取 Schur 补
$$
 \begin{pmatrix}J&Y_b\\Y_b^\top&I\end{pmatrix}
$$
的任一对角块，等价地得到 (1) 或 (3) 的右边。即使 G 奇异，这个操作也有效。Y 的选择按所有列和实测行一次完成，无须事先知道最优系数。

## 4　全列低能量必须在哪个尺度失稳

令
$$
        D=I-Y^\top J^{-1}Y,\quad v=Y^\top J^{-1}e,\quad h=e^\top J^{-1}e.
$$
有 $0\preceq D\preceq I,\ h\le2,\ \|v\|^2\le h$，最后一项由 $J^{-1/2}YY^\top J^{-1/2}\preceq I$。若 v 对 D 的核有非零分量，则 $A_{\rm core}=0$。否则
$$
            A_{\rm core}=\frac{R}{h+v^\top D^\dagger v}
                    =\frac{R}{h+\sum_{\nu_i>0} v_i^2/\nu_i} .           \tag{5}
$$
其中 $\nu_i,v_i$ 分别为 D 的特征值和 v 在该正交基的分量。事实上式 (3) 的矩阵为
$$
                 \begin{pmatrix}D&-\sqrt{b/R}\,v\\
                   -\sqrt{b/R}\,v^\top&1-bh/R\end{pmatrix}.
$$
对每个特征分量完成平方即可。若某个零方向与 v 配对非零，所有 $b>0$ 都不合法，否则容许的最大 b 正好为 (5)。

因此若冻结见证存在，则 $A_{\rm core}<2$，必须有如下两种情形之一。

* D 有零方向，且目标能读到它。
* 至少一个带非零目标分量的正特征值 $\nu$ 满足
$$
                   0<\nu<4/(R-4)\ll1/H.                                \tag{6}
$$

更强地，在第二种情形，$R>16$ 时有
$$
                 \sum_{0<\nu_i\le16/R}v_i^2/\nu_i>R/4.
$$
因为较大特征值的贡献至多 $R/8$，h 至多 2。这个条件不要求 D 所有方向有固定正下界。仅需控制一个目标在越来越窄的正谱段上的逆矩，并单独处理恰好为零的方向。$D$ 与[上轮的谱测度](r22ridge.md)来自不同的矩阵。这里的 $R^{-1}$ 尺度由题面常数 2 直接指定。

**适用边界。** 这是对完整合法列的确定性必要条件。将原题化成 (3) 在余行上的检验只给一个充分的排除方案。即使 (3) 在 $b=2$ 失败，全部其余行仍可能将最小值抬回 2。若只看这些粗糙行，确实可能出现常数被全部消除的组合模型，例如分层稿第 6 节的例子未经随机关闭时即可完全拟合。件数估计 (4) 不能单独控制 (6)。[CriticalBlock](lean/CriticalBlock.lean) 检查齐次化、压缩判据和谱计数中的有限不等式。分解 (2) 的构造及解析界仍由本稿给出。
