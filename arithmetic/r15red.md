# 同一中心的三重配对与局部导子的符号检验

这里固定任意充分大的偶中心 N。先把低能量造成的缺口写成三个真实配对数的乘积，消掉未知筛权。再只用 N 的因子上的 GRH，推出许多特征必须同时出现确定方向的相关。没有把这个必要条件当成矛盾。解析部分为纸笔推导。

## 1　实际配对和三轴检验

写 $L=\log N,\ H=S_N N/L^2$，$S_N$ 取 [r14reuse](r14reuse.md) 的精确奇异级数。取固定非负非零函数 $W\in C_c^\infty((.43,.57))$，取非负 $\Phi\in C_c^\infty((1/3,2/3))$ 在 $[.43,.57]$ 上为 1。令
$$
 \mathcal Y=\{y\text{ 素数}:N^{.26}<y\le N^{.30},\ y\nmid N\},
 \quad M=\sum_{y\in\mathcal Y}1/y,\quad \nu_y=1/(My).
$$
有 $M\to\log(.30/.26)>0$。下文 d 可以是 y，也可以是 yz，其中 $y,z\in\mathcal Y$，包括 $y=z$。对模 N 的乘法特征 $\chi$ 定义
$$
 P_\chi=\sum_{p\ \rm prime}\Phi(p/N)(\log p)\chi(p),\qquad
 V_\chi(d)=\sum_{v\ \rm prime} W(dv/N)(\log v)\chi(v).
$$
下标 0 指主特征，$P_0\asymp N,\ V_0(d)\asymp N/d$，由素数定理得到，删掉 N 的素因子损失至多 $O(L)$。定义
$$
 A_d=\frac{\varphi(N)}{P_0 V_0(d)}
  \sum_{\substack{v\ {\rm prime}\\p=N-dv\ {\rm prime}}}
       W(dv/N)\Phi(p/N)(\log v)(\log p).
$$
这些行自动有 $(v,N)=(p,N)=1$，否则 $p=v\mid N$，而 $v\ll N^{.74}$、$p>.43N$。补数中的 v 大于立方根且不超过 $O(N^{.74})$。设 $m(d)$ 为上式中权重非零的行数，每行计一次。由 $S_N\asymp N/\varphi(N)$ 和逐项对数界，
$$
          H A_d/d\ll m(d)\ll H/d,\qquad 0\le A_d\ll1 .                \tag{1}
$$
右侧用 [r14reuse 第 2 节](r14reuse.md) 同一个二维上筛，直接在 $v\asymp N/d$ 上同时筛 v 与 $N-dv$。d 至多有两枚不同的大素因子，修正一致有界。该上筛无需 $d>\sqrt N$，只需 $N/d$ 在固定正幂以上。

记 $E(w)$ 为中央窗口中全部非空标签的能量，筛权和标签按 r14reuse 定义。对不同的 $y,z$ 有 $yz>\sqrt N$，故对任意合法权
$$
        f_w(y)+f_w(z)-f_w(yz)=1 .
$$
因此
$$
 \boxed{\displaystyle
  T_N=\sum_{y,z\in\mathcal Y}\nu_y\nu_z A_y A_z A_{yz}
       \ll E(w)/H+N^{-.26}.}                                      \tag{2}
$$
事实上对 $y\ne z$ 用 $1\le3(f_w(y)^2+f_w(z)^2+f_w(yz)^2)$。在每项保留与平方配对的那个 A，另外两个 A 都用 (1) 的上界。再用 (1) 把留下的 $\nu_y A_y$ 和 $\nu_y\nu_z A_{yz}$ 分别换成 $O(m(y)/H)$ 与 $O(m(yz)/H)$。单轴项的另一变量按概率求和，双轴项至多因次序重复两次，且单轴和双轴的标签完全分离。对角线用 $\sum_y\nu_y^2\le\max\nu_y$。证毕。

本段先给粗界。[七点覆盖](r15cover.md) 进一步将下述统一删除数降到 7，且不使用解析前提。如果还知道 $E(w)<2$，则可把零乘积说得更精确。凡出现真实单轴行但 $|f_w(y)|\ge1/4$ 的点不足 32 个。其余有单轴行的点两两配对，任何出现双轴行的边都满足 $|f_w(yz)|>1/2$，故这种边不足 8 条。删除这些点和边的端点后，余下任意两个不同点都满足 $A_y A_z A_{yz}=0$。因此在任意不交的两个子带间，同一小组删除就保证每个三重配对至少缺失一条边。

## 2　无未知权重的有符号检验

写 $a=\sum_y\nu_y A_y$，则有精确恒等式
$$
 2\sum_y\nu_y(A_y-1)
 +\sum_{y,z}\nu_y\nu_z A_y A_z(A_{yz}-1)
       =-1-(a-1)^2+T_N.                                             \tag{3}
$$
特别是单轴或双轴某一项的平均偏差可能接近零，合并后仍有一个单位的强制负差。定义
$$
 R_\chi=2\sum_y\nu_y\chi(y)\frac{V_\chi(y)}{V_0(y)}
       +\sum_{y,z}\nu_y\nu_z A_y A_z\chi(yz)\frac{V_\chi(yz)}{V_0(yz)} .
$$
乘法特征正交给
$$
 A_d-1=\frac1{P_0V_0(d)}\sum_{\chi\ne0}\chi(-1)
                           \overline{P_\chi}\chi(d)V_\chi(d).
$$
因为 $p+dv\equiv0\bmod N$ 在两个支撑上只可能等于 N，主特征贡献正好是 1。将其代入 (3) 得
$$
 \mathcal S_N:=\frac1{P_0}\Re\sum_{\chi\ne0}
                     \chi(-1)\overline{P_\chi}R_\chi
       =-1-(a-1)^2+T_N .                                           \tag{4}
$$
此量只取决于 N 和预先给定的两个光滑函数。$R_\chi$ 含有由真实配对计算的 $A_y$，所以这不是对所有 N 使用同一固定序列。若只取偶特征，同时会引入 $p=dv$ 这一恒无解的方向。因此式 (4) 必须保留两个奇偶层及它们的相对符号。

写 $R_\chi=\sum_{1\le n<N}r(n)\chi(n)$，在系数中只用 $(n,N)=1$ 的项。$r(n)\ge0$，有
$$
       \sum_n r(n)=2+a^2,\qquad \|r\|_\infty\ll L/N,
       \qquad\sum_{\chi\bmod N}|R_\chi|^2\ll\varphi(N)L/N .           \tag{5}
$$
第二式因为 $n=yv$ 或 $n=yzv$ 的分解至多两种，v 是唯一不可见素因子。每种分解的系数含至多 $O(1/d)$ 的选择权和 $O(dL/N)$ 的内权。第三式由前两式和特征正交得到。

## 3　多少个大导子必须参与

以下只在题面定义的局部 GRH 下使用。全部模 N 非主特征都由导子 $d\mid N$ 的本原特征提升。由光滑显式公式有
$$
                       \max_{\chi\ne0}|P_\chi|\ll\sqrt N\, L.        \tag{6}
$$
证明可沿 [r13red 第 4 节](r13red.md) 的光滑公式，对第 4 节下文给出的零点和取绝对值。每个单位高度的零点数为 $O(\log(N(2+|t|)))$，高次素数幂贡献 $O(\sqrt N L)$，主极点不出现。因此删去任何 K 个非主特征对 (4) 的影响至多
$$
             C\sqrt{K\varphi(N)L^3}/N,                              \tag{7}
$$
由 (5)、(6) 和 Cauchy 得到。对任意固定 $\epsilon>0$，删除
$K\le N^2/(\varphi(N)L^{3+\epsilon})$ 个特征只损失 $o(1)$。

特别地，令 $\ell=\log L$。所有导子 $\le N\exp(-10\ell^2)$ 的特征可以一起删去。这样的特征数至多
$$
 N\sum_{\substack{e\mid N\\ e\ge\exp(10\ell^2)}}1/e
 \le N L^{-10}\prod_{p\mid N}(1-p^{-1+1/\ell})^{-1}
 \ll N L^{-10}\ell^{O(1)}.
$$
对 $p\le L$ 利用 $p^{1/\ell}\le e^{1}$ 及 Mertens 估计；对 $p>L$ 至多有 $L/\ell$ 枚，每项 $p^{-1+1/\ell}\le e^1/L$。模 N 的实特征个数至多 $2^{\omega(N)+1}=N^{o(1)}$，也可一并删去。

**逐中心必要条件。** 若 $E(w)=o(H)$，在余下的非实大导子特征中至少有
$\gg N^2/(\varphi(N)L^3)$ 个满足
$$
      \Re\{\chi(-1)\overline{P_\chi}R_\chi\}
                  \le -P_0/(2\varphi(N)).                          \tag{8}
$$
否则不满足 (8) 的所有项合计至多贡献 $1/2$ 的负差，而 (7) 显示满足者若不足充分小常数倍的给定数量，只能再贡献 $1/4$ 的负差，与 (2)、(4) 矛盾。这里只在参数范围和符号上得到了必要条件，尚未排除大批如此排列的特征。

## 4　换成低高度零点相位

取任意固定 $\tau>0$。记 $\mathcal C$ 为上节保留的非实大导子特征，每一 $\chi$ 的本原来源记 $\chi^*$，其非平凡零点写成 $\rho=1/2+i\gamma$，计重数。置
$$
 D_\chi=\sum_{\rho:\,|\gamma|\le L^\tau}
         \widetilde\Phi(\rho)e^{i\gamma L},\qquad
 \widetilde\Phi(s)=\int_0^\infty\Phi(u)u^{s-1}\,du .
$$
则在同样的低能量序列上有
$$
        \frac{\sqrt N}{P_0}\Re\sum_{\chi\in\mathcal C}
               \chi(-1)\overline{D_\chi}R_\chi
        =1+(a-1)^2+o(1).                                           \tag{9}
$$
确实，[显式公式](https://kskedlaya.org/18.785/errorbounds.pdf#page=4) 在光滑权下给
$P_\chi=-\sqrt N D_\chi+O(\sqrt N L^{-3})$，一致于 $\mathcal C$。具体地，Mellin 变换沿竖线任意次衰减，截断损失在除以 $\sqrt N$ 后为 $O_j(L(L^\tau)^{1-j})$，取 j 充分大即可。去掉素数平方时，因 $\chi$ 非实，$\chi^2$ 仍非主。对 $\Phi(r^2)$ 和长度 $\sqrt N$ 应用一次 (6)，平方项损失仅 $O(N^{1/4}L)$；三次及更高次幂总量 $O(N^{1/3}L^2)$。提升损失与平凡零点修正也在余量内。最后按 (5) 用 Cauchy，换相位后的归一化总误差 $O(L^{-5/2})$，由 (4)、(7) 得 (9)。

式 (9) 保留了真实短前缀的系数。如果可以将此相关对某个 $\tau$ 一致地压到 $1-c$ 以下，便能排除低能量中心。局部 GRH 本身给出的直接绝对值估计仍不具备这一步的抵消。


