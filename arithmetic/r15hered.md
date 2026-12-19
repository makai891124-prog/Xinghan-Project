# 异常中心的任意子集，卷积次数与加性能量

沿用 [r15shift.md](r15shift.md) 的全导子条件 $\mathcal G$ 与大谱中间引理。这里给出两种不同强度的遗传性结论。第一种针对真正缺少素数对的中心，适用于所有固定次数。第二种不要求缺少素数对，但单轴只用一枚不可见素数供给。第二种不声称只用三因子行时也有同样结论。

设 $\mathcal A\subset[X,2X]\cap\mathbb Z$，$b=|\mathcal A|$。令 $r_k(h)$ 为两列各 k 个元素的有序元组满足第一列总和减第二列总和等于 h 的个数，允许重复。记
$$
 E_k(\mathcal A)=r_k(0)=\int_{\mathbb T}|\widehat{1_\mathcal A}|^{2k},\qquad
 \sum_h r_1(h)^2=E_2(\mathcal A).
$$
若每个 k 项和至多由一个无序多重集产生，称为 $B_k$ 集，必有 $E_k\le k!b^k$。

## 1　缺少真素数对和冻结证书的遗传性

任给固定整数 $k\ge1$、$\epsilon>0$，所有充分大的 X 及中央窗口没有真素数对的偶中心的任意子集 $\mathcal A$ 都满足
$$
              E_k(\mathcal A)\ge b^{2k}X^{-1/3-\epsilon}.             \tag{1}
$$
因此任意 $B_k$ 子集的大小至多 $(k!)^{1/k} X^{(1/3+\epsilon)/k}$。这同样适用于所有 $j\ge3$ 的冻结证书中心的并集。因为中央窗口包含在每一个这种 j 的窗口里，而 $4\mid N$ 排除 $p=N/2$ 为素数，任何真配对都成双，证书扣去粗半素数后已经至少为 2。

先取 $N\in[X,1.03X]$，令 $Q=\lfloor X^{1/25}\rfloor$，$F=F_Q$，$u(n)=\Lambda(n)1_{.45X\le n\le.55X}$。由 [r15energy 第 5 节](r15energy.md)，缺少真素数对时
$$
             \sum_n F(N-n)u(n)\le -c X .
$$
这里直接使用该节**模型**的主项计算，未对 N 删除任何例外。令 $C(h)=X^{-1}\sum_n F(n)F(n+h)$。由 Cauchy 和 $\|u\|_2^2\ll X\log^2 X$ 得
$$
 \sum_h r_1(h)C(h)\gg b^2/\log^2 X .
$$
令 $d\mu(\alpha)=X^{-1}|\widehat F(\alpha)|^2d\alpha$。其总质量 $C(0)\le X^{o(1)}$。对非空集合由上式知总质量为正，故用 Jensen，
$$
 \sum_h r_k(h)C(h)=\int|\widehat{1_\mathcal A}|^{2k}d\mu
 \ \ge\ \frac{(\sum_h r_1(h)C(h))^k}{C(0)^{k-1}}
 \ \ge\ b^{2k}X^{-o(1)} .                                          \tag{2}
$$
要点是 $r_k$ 等于 $r_1$ 的 k 次卷积。用 [r15shift 式 (S)](r15shift.md)，取 $\theta>1/3$ 足够靠近 $1/3$，大位移集外总贡献至多 $b^{2k}X^{-\sigma}$。对每个 h，由 k 项和表示函数与其平移的 Cauchy 不等式，$r_k(h)\le r_k(0)$。因此右侧迫使 $E_k(\mathcal A)X^{\theta+o(1)}\ge b^{2k}$，得到 (1)。覆盖整个倍长段只须 O(1) 个短段，取含最多点的一段，用 $E_k$ 对包含关系的单调性即可。

**固定测试版。** 若预先列出对数幂个 $\sum|u|^2\le X^{1+o(1)}$ 的实测试，每个中心至少有一个满足
$|\sum F(N-n)u(n)|\ge X^{1-\delta}$，按箱及符号选出至少 $bX^{-o(1)}$ 个中心。把 (2) 的损失改为 $X^{-2k\delta-o(1)}$。只要 $\theta+2k\delta<1/3+\epsilon$ 且 $2k\delta<\sigma$，同样得到 (1)。特别地，[r15energy 第 2 节](r15energy.md) 的双轴总数不足中心可用此法，因每个箱的主量 $\gg X$，删去高次素数幂只损失 $O(X^{1/2+o(1)})$。

## 2　单轴稀少中心的二阶结论

固定 $D=X^\lambda,\ .24\le\lambda\le .28$，取 $Y=X/D$ 及 $N\in[X,1.03X]$。取 $x\in[D,1.005D]$ 为不整除 N 的素数。记 $m_2(\{x\})$ 为中央窗口中精确单轴标签 x、补数为两个互异素数乘积的行数。固定足够小的绝对常数 $c_0>0$。任给 $\epsilon>0$，取 $\delta>0$ 足够小，设 $\mathcal A$ 中每个中心都至少有 $DX^{-\delta}$ 枚 x 满足
$$
                  m_2(\{x\})<c_0 H/x,\qquad H=S(N)N/\log^2N.
$$
则
$$
 E_2(\mathcal A)\ge b^4 X^{-\epsilon}
              /\max\{D^2,\ D Y^{1/3}\}.                             \tag{3}
$$

为直接使用 (S) 的完整支撑，取两个整数 $Y_1=\lfloor .235Y\rfloor,\ Y_2=\lfloor .240Y\rfloor$。共同的 $Q_v=\lfloor X^{.21}\rfloor$，令
$$
 W_i(v)=1_{1\le v\le2Y_i}(\Lambda(v)-g_{Q_v}(v)),\quad
 C_i(k)=Y^{-1}\sum_v W_i(v)W_i(v+k).
$$
(S) 对两个 $C_i$ 都成立，例外大小 $O_\theta(Y^\theta)$，余下 $|C_i(k)|\le Y^{-\sigma}$，允许减小 $\sigma$。确实 $Y_i\asymp Y$，$Q_v$ 介于 $Y_i^{.26}$ 和 $Y_i^{.30}$ 之间；照 [r15shift 第 3 节](r15shift.md) 比较原 $Y_i^{1/3}$ 与 $Q_v$ 即得。零位移另列，全部位移有 $|C_i(k)|\le X^{o(1)}$。

对任一上述低频 x，
$$
 \sum_{2Y_1<v\le 2Y_2}\Lambda(v)\Lambda(N-xv)
       \le c_0 O(S(N)Y)+O(X^{1/2+o(1)}).
$$
因真素数行都在中央窗口，且 $v\asymp Y>N^{1/3}$。任一端是高次素数幂的损失由平凡计数。把 $\Lambda(v)$ 换成 $g_{Q_v}(v)$ 时，[r15v 第 3 节](r15v.md) 的主项证明仍成立，得
$$
      S(N)\frac{x-1}{x-2}(2Y_2-2Y_1)+O(Y X^{-.005}).
$$
具体地，对 $p=N-xv$ 使用固定区间两端的 GRH 进度类估计或乘法特征显式公式，代替光滑权版本，误差仍为 $O(Q_v\sqrt X X^{o(1)})$。所以每个中心都能选出同一个端点 i 下至少 $DX^{-\delta}/2$ 枚 x，使
$$
              \left|\sum_v W_i(v)\Lambda(N-xv)\right|\gg Y.
$$
这只用两端之差的绝对值下界，不要求两种端点同时大。按端点选取至少一半的中心，不妨仍记作 $\mathcal A$。

沿 [r15twin 第 3 节](r15twin.md)，把 W 换成 $W_i$，令
$$
 K(h)=\sum_{x\mid h}|C_i(h/x)|^2,\qquad
 T=\sum_h r_1(h)K(h).
$$
x 在这个和中遍历全带素数。支撑条件仍保证 $1\le N-xv\le2X$。同一检验张量的 Cauchy 给 $T\gg b^2 X^{-2\delta-o(1)}$，因为每枚入选 x 的投影现在是固定比例。对 $0<|h|\le X$，至多四个带内 x 整除 h。除至多 $O_\theta(DY^\theta)$ 个这种位移外，$K(h)\le4Y^{-2\sigma}$。对零位移用 $K(0)\ll DX^{o(1)}$，对其余例外用 $K(h)\le X^{o(1)}$ 和 Cauchy，故
$$
 b^2 X^{-2\delta-o(1)}
 \ll bD X^{o(1)}
       +(D Y^\theta E_2(\mathcal A))^{1/2}X^{o(1)}
       +b^2Y^{-2\sigma}.
$$
先选 $\theta$ 使 $\theta-1/3<\epsilon/4$，再取 $\delta<\min(\epsilon,\sigma)/100$，末项可吸收。若第一项占优则 $b\ll DX^{2\delta+o(1)}$，用 $E_2\ge b^2$；若第二项占优，直接平方即可。得到 (3)，常数比例的删点损失已计入余量。


## 3　与真素数对无关的能量异常

给定 $\epsilon>0$，存在 $c_\epsilon>0$，使所有满足
$$
                 \inf_w E(w)<c_\epsilon H
$$
的偶中心的任意子集 $\mathcal A$ 均有
$$
                 E_2(\mathcal A)\ge b^4 X^{-1/2-\epsilon}.           \tag{4}
$$
这里 $E$ 为所有非空行的能量。甚至只需计入二因子单轴与三因子双轴两种行。特别地，Sidon 子集至多 $O_\epsilon(X^{1/4+\epsilon})$ 个点。

证明。取 $0<\rho<\min(.002,\epsilon/100)$，在 [r15energy 第 2 至 4 节](r15energy.md) 的组合中仅取
$$
 X^{1/4-2\rho}\le A\le X^{1/4-\rho},\qquad
 D_j=1.2\sqrt X\,(1.005)^j,\qquad
 0\le j\le\lfloor\rho\log X/\log(1.005)\rfloor,\qquad B=D_j/A.
$$
A 仍按 $1.005$ 倍分箱。两类轴箱尺度 D 均有 $|\log_X D-1/4|\le4\rho$。共有 $\gg_\rho(\log X)^2$ 个箱对，各双轴行无重复。若每箱真实双轴总数均 $\gg H/\log^2 X$ 且所有端点箱的低频单轴均少于 $D X^{-\delta}$ 枚，则同一删点计数仍只损失 $O(X^{1-\delta})$ 行每箱。剩下的双轴行总数 $\gg_\rho H$。按每枚单轴 r 的双轴总度数 $\ll H/r$，单轴实际数量 $\ge c_0 H/r$，用 $1\le3(f_x^2+f_y^2+f_{xy}^2)$ 即得 $E\gg_\rho H$。选择 $c_\epsilon$ 比此常数小。

因此每个异常中心要么有一个固定双轴计数测试不足，要么有一个端点箱低频单轴过多。对数幂个选择中取覆盖最多点的一组。前者用第 1 节的固定测试版，后者用 (3)，两处先以 $\epsilon/4$ 代替 $\epsilon$。因 $\max(D^2,DY^{1/3})\le X^{1/2+8\rho}$，故 (4) 成立，仍可吸收对数幂损失与有限个短区间。

对此处只知二阶结论的集合，Jensen 用概率密度 $|\widehat{1_\mathcal A}|^2/b$ 还给出
$$
             E_k(\mathcal A)\ge E_2(\mathcal A)^{k-1}/b^{k-2}
                    \quad(b>0,\ k\ge2).
$$
没有得到第 1 节那样不随 k 损失的指数。直接把 (2) 的 C 换成 K 会在分母付 $K(0)^{k-1}$，其粗上界含 $D^{k-1}$。这就是两种遗传性结果之间仍有区别的地方。

