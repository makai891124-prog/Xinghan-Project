# 两次投影共用位移矩阵，单轴供给的立方根例外界

这是本轮的主要新论证。下文按 [位移推论](r15shift.md) 的 (S) 及 [内变量估计](r15v.md) 所写的全导子输入 $\mathcal G$ 工作。正文是待复审的纸笔证明。附带 Lean 文件只证明两个投影之间的有限不等式。未假定一个稀疏例外集可以忽略。

## 1　统一陈述

固定 $1/3<\theta<5/12$。取 $N\in[X,2X]$ 为偶数，$L=\log X$，$X^{.24}\le D\le X^{.28}$，$Y=X/D$。x 遍历 $[D,1.005D]$ 内的素数，计数时要求 $x\nmid N$。取 [r15v.md](r15v.md) 的任一种固定内序列 $U(t)$ 和光滑密度 $B$。分别是约 $.48Y$ 的一枚素数，以及约 $.60\sqrt Y$ 与 $.80\sqrt Y$ 的两枚素数相乘，均带对数权。还允许该文第 4 节的两个略有差别的尺度 $U_1,U_2$，其中 $U_1U_2=Y$，$Y^{.49}\le U_1\le\sqrt Y$。两种序列的各素因子对大 X 都超过 $N^{1/3}$，前者与后者的奇偶性相反。定义
$$
 R_x(N)=\sum_t \Lambda(N-xt)U(t),\quad
 M_x(N)=Y\left(\int B\right) S(N)\frac{x-1}{x-2},
\quad S(N)=2\prod_{q>2}\left(1-\frac1{(q-1)^2}\right)
          \prod_{2<q\mid N}\frac{q-1}{q-2}.
$$
q 在乘积中遍历素数。取任意**预先指定**的对数幂个 D 和两种测试。存在 $\delta>0$，使除了 $O_\theta(X^\theta)$ 个中心外，对每个测试
$$
 \#\{x:\ x\nmid N,\ |R_x(N)-M_x(N)|>Y X^{-\delta}\}
        \le D X^{-\delta}.                                      \tag{1}
$$
外层 $\Lambda$ 可直接换成只计素数的 $\Lambda_*$。二次及以上幂的数量 $O(\sqrt X L)$，而 $Y\ge X^{.72}$ 且 $U(t)\ll L^2$。当中心改在 $[X,1.03X]$ 内时，以上所有行均在中央窗口。两种余因子分别是平方自由的二因子、三因子行，精确标签都是 $\{x\}$。

## 2　同一个误差有两种观察方法

取 $Q=\lfloor X^{1/25}\rfloor$，$Q_v=\lfloor X^{.21}\rfloor$。用 (S) 中的 $F=F_Q$，记
$$
 W(t)=U(t)-g_{Q_v}(t)B(t/Y).
$$
r15v.md 给出 $\sum_t\Lambda(N-xt)g_{Q_v}(t)B(t/Y)=M_x(N)+O(Y X^{-c_0})$，其中 $c_0>0$ 固定，及
$$
 |W(t)|\ll X^{o(1)},\quad \sum_t |W(t)|^2\ll Y X^{o(1)},\quad
 \int_0^1|\widehat W(\alpha)|^4\,d\alpha\ll Y^{2.52}X^{o(1)} .        \tag{2}
$$
截断点取整不影响估计。另一端也有
$$
 \sum_t g_Q(N-xt)U(t) = M_x(N)+O(YX^{-c_0}),                       \tag{3}
$$
可缩小 $c_0$。为检验 (3)，把 $g_Q$ 按整除展开，$d\le Q$ 的系数绝对值和至多 $QX^{o(1)}$。$x>d$，t 的全部素因子也大于 d，故 $d\mid N-xt$ 只可能在 $(N,d)=1$ 时成立。单素数时一个指定可逆类上的和为 $Y\int B/\varphi(d)+O(Y^{1/2}X^{o(1)})$。两素数时固定第一枚，先在第二枚上用 $\mathcal G$ 的进度类估计，再对第一枚用素数定理带同一零点输入，余项 $O(Y^{.76}X^{o(1)})$。全部误差容许固定幂节省。平均主项逐素数为 $1-1/(q-1)^2$ 或 $1+1/(q-1)$，视 $q\nmid N$ 或 $q\mid N$。按 r15shift.md 第 3 节截断误差为 $O(YQ^{-1/2}X^{o(1)})$。因 x 大于 Q，补上 $(x-1)/(x-2)$ 只改变 $O(Y X^{-.24+o(1)})$。这也解释了两个主项的一致性。

于是称 (1) 左侧的 x 为坏轴时，若 $\delta<c_0/2$，对每个坏轴都有
$$
 \left|\sum_t \Lambda(N-xt)W(t)\right|,\quad
 \left|\sum_t F(N-xt)U(t)\right|\ \ge\ \tfrac12 Y X^{-\delta}.
                                                                    \tag{4}
$$
同一个坏轴在两式中入选。下面无需两种误差的符号相同。

## 3　第一投影。坏轴迫使位移有高权重

固定一个 D、一种测试。设违例中心集合为 $\mathcal A$，$b=|\mathcal A|$，即每个中心有超过 $DX^{-\delta}$ 个坏轴。把 (S) 的输入指数取为 $\theta_0=(1/3+\theta)/2$，其节省记为 $\sigma$。为所有 x 和所有 $N\in\mathcal A$ 定义
$$
 u_{N,x}(p)=
 \begin{cases}
 Y^{-1/2} W((N-p)/x),& x\mid N-p,\\
 0,& \text{其余情形}.
 \end{cases}
$$
p 取 $1,\ldots,2X$，因支撑所限已包含所有非零位置。即使 x 不是坏轴也照样定义。令
$$
 C(h)=Y^{-1}\sum_t W(t)W(t+h),\quad
 K(h)=\sum_{x\mid h}|C(h/x)|^2,
 \quad T=\sum_{N,M\in\mathcal A}K(N-M).                              \tag{5}
$$
K 只对本带素数 x 求和，约定每枚 x 都整除零。$K(N-M)=\sum_x\langle u_{N,x},u_{M,x}\rangle^2$，所以矩阵既逐项非负又半正定。由 (2)、Parseval 及带内素数个数，
$$
 K(0)\ll D X^{o(1)},\qquad K(h)\ll X^{o(1)}\ (0<|h|\le X),\qquad
 \sum_{h\in\mathbb Z}K(h)\ll D Y^{.52}X^{o(1)}\le X^{.6544+o(1)}.       \tag{6}
$$
第二项用 $0<|h|\le X$ 最多有四枚不同的本带素因子。第三项对每个 x 换元 $h=xk$。没有把 h=0 的代价当作常数。

使用同一个检验张量 $Z(x,p,r)=1_{x\mid p-r}\Lambda(p)\Lambda(r)/Y$，其平方范数 $\ll D^2 X^{o(1)}$，因为每个 x 至多有 $O(X^2/D)$ 对位置。定义 $U_N(x,p,r)=u_{N,x}(p)u_{N,x}(r)$。则
$$
 \langle U_N,Z\rangle=
    \sum_x Y^{-2}\left(\sum_t\Lambda(N-xt)W(t)\right)^2
      \ge D X^{-3\delta}/4 .
$$
同余限制不影响固定 x 的平方，但把 Z 的代价降低了约 D 倍。对 $\sum_N U_N$ 用 Cauchy 得
$$
                  T\ \gg b^2 X^{-6\delta-o(1)}.                        \tag{7}
$$

## 4　第二投影。用同一位移权检验外端

记 $s_{Nx}$ 为坏轴上的第二个和的符号，其余取零。置
$$
 V_N(x,t)=X^{-1/2}s_{Nx} F(N-xt),\qquad
 w(x,t)=X^{-1/2}U(t).
$$
t **必须容许全部整数**，不能只在 U 的支撑上建立 $V_N$。取 $|t|\le 3Y$ 已足够。$\|w\|^2\ll X^{o(1)}$，$\langle V_N,w\rangle\ge X^{-2\delta}/2$。于是
$$
  R=\sum_{N,M}K(N-M)\langle V_N,V_M\rangle
     \gg X^{-4\delta-o(1)}T .                                         \tag{8}
$$
证明可将 w 归一化，沿其方向正交投影。保留下来的项因 K 逐项非负而有上述下界。余项为 $\|\sum_N U_N\otimes V_N^\perp\|^2\ge0$。缺少半正定性或逐项非负性中的任一性质都会使这一推理失去保证。

## 5　同余采样误差

令 $r_h=\#\{(N,M)\in\mathcal A^2:N-M=h\}$。对固定 h 记 $G_h(n)=F(n)F(n+h)$，$C_h=\sum_nG_h(n)$。写
$$
 \sum_{n\equiv a\bmod x}G_h(n)=C_h/x+E_{x,a}.
$$
此式针对完整支撑。由 $F(n)\ll X^{o(1)}$ 及 [加法大筛](https://kskedlaya.org/18.785/largesieve2.pdf#page=1)，
$$
 \sum_{x,a}|E_{x,a}|^2 =
 \sum_x\frac1x\sum_{j=1}^{x-1}|\widehat G_h(j/x)|^2
 \ll X^{2+o(1)}/D .
$$
各 $j/x$ 都既约，间距至少 $(1.005D)^{-2}$，$D^2<X$。令 $c_{x,a}$ 为 $N-M=h,\ M\equiv a\bmod x$ 的对数，则
$$
 \sum_{x,a} c_{x,a}^2\ll D r_h+r_h^2 .
$$
对角逐轴相加，非对角只须计数 $x\mid M-M'$。故即使符号依中心而变，按 $n=M-xt$ 换元，Cauchy 仍给出
$$
 \sum_{N-M=h}\langle V_N,V_M\rangle
 \le O(r_h |C_h|/X)+X^{o(1)}\left(\sqrt{r_h}+r_h/\sqrt D\right).         \tag{9}
$$
第一项用 $\sum_x 1/x=O(1)$。第二项先对绝对值求和再除以 X。把它按 K 求和，第一部分由 Cauchy 得 $X^{o(1)}(T\sum K)^{1/2}$。对 (9) 的主项分成零、(S) 的非零例外、其余三组，分别使用 (6)、$r_h\le b$、(S)。因此
$$
 R\ll X^{o(1)}\left[bD+bX^{\theta_0}+X^{-\sigma}T+
          X^{.3272}\sqrt T+ D^{-1/2}T\right].                            \tag{10}
$$
特别注意，若只对 (9) 使用逐 h 的最坏上界，就无法利用 (7)。

## 6　闭合及量词

取 $0<\delta<\min(c_0,\sigma,\theta-\theta_0,.01)/100$。由 (8) 和 (10) 吸收两项 T，再用 $2uv\le u^2+v^2$，
$$
 T\ll X^{4\delta+o(1)} b X^{\theta_0}
        +X^{8\delta+.6544+o(1)}.
$$
结合 (7)，
$$
 b\ll X^{\theta_0+10\delta+o(1)} + X^{.3272+7\delta+o(1)}.
$$
两项都严格小于 $X^\theta$ 的幂次。因而对任一固定对数幂个箱和两种内测试同时成立。把 $\delta$ 再减小即可从 $\Lambda$ 转到 $\Lambda_*$。这证明 (1)。

[有限投影](lean/TwinGram.lean) 和 [吸收不等式](lean/TwinBound.lean) 分别核验 (7)、(8) 和归并两式时的代数。大筛、(S) 和素数计数并未在这两个文件内证明。此论证把大部分坏轴必须共享同一批位移这一事实用于全部权重，仍容许 $X^\theta$ 个中心完全失败。

