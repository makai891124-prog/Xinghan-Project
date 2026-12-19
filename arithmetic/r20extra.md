# 固定幂预算超过六分之一次方的一段

本稿给出一个逐中心的纸笔补充。第一步筛出有一枚可见素因子、但全部素因子都较大的真实行。第二步证明要消除这些行，必须在虚拟空标签上付出很大的平均查询代价。超过 $1/6$ 的微小增益使用 [Maynard 定理 1.2](https://arxiv.org/pdf/2006.08250#page=3) 的三因子分布，不需要 GRH。依赖和参数单列如下，未作 Lean 机检。

## 1　下界

设 N 为充分大偶数，$L=\log N$，$H=N^2/(\varphi(N)L^2)$。p 遍历 $[N/3,2N/3]$ 中的素数，置 $n=N-p$。可见轴为 $q\le N^{1/3}$ 的素数，标签记录其中整除 n 的轴，$\mathcal P^+$ 只取标签非空的行。令
$$
 \xi=2\cdot10^{-10},\qquad \beta=1/6+\xi,\qquad z=N^\beta .
$$
存在绝对常数 $c,c'>0$，使以下两个结论成立。

* 对任意有限支撑实权 $w$，$w_1=1$，$f(n)=\sum_{d\mid n}w_d$，有
$$
 \sum_{d>1}\min(1,(-w_d)_+)\log d\le c z L
 \quad\Longrightarrow\quad
                  \sum_{p\in\mathcal P^+} f(N-p)^2\ge c'H .        \tag{1}
$$
这尤其适用于冻结命题的全部合法权。这里没有限制正权大小，也无须另加平方自由或列长限制。
* 查询哪些素数整除 n 时，给定随机种子后可以依照先前的回答自适应选择下一枚素数。若只靠这种查询访问行，输出非负，且每个种子在全零回答路径上输出 1，记第 p 行的输出为 $Y_p$。若全零路径上查询过的**不同**素数的对数和的期望不超过 $c z L$，则
$$
                   \sum_{p\in\mathcal P^+}(\mathbb E Y_p)^2\ge c'H . \tag{2}
$$

两式均允许预算取 $N^\alpha$，其中 $\alpha\le1/6+2\cdot10^{-10}$。这个估计没有给出不加预算限制时的下界。

## 2　预备筛法

记 $P$ 为中央素数行数，$P\sim N/(3L)$。只使用与 N 互素的素因子，置
$$
 g_p=1/(p-1),\qquad
 B=\frac P L e^{-\gamma}\frac N{\varphi(N)}
               \prod_{p\nmid N}\left(1-\frac1{(p-1)^2}\right)\asymp H .
$$
本节乘积中的 p 遍历素数，$g_m=1/\varphi(m)$ 用于平方自由 m。定义 $S_m(Z)$ 为 $m\mid n$ 且 n 无小于 Z 的素因子的真实行数，其中 $P^-(m)\ge Z$。对不超过 $N^{1/3}$ 的小素数，整除 N 者不能整除 n，因其必须同时整除中央大素数 p。置
$$
                   R(m)=\#\{p:m\mid n\}-P/\varphi(m).
$$
沿 [第九轮第 2 节](r9mixed.md) 及 [Rosser–Iwaniec 线性筛](https://www.suzuyu1729.com/notes/NagoyaSeminar2022/RosserIwaniec.pdf#page=98)，对 $Z=N^u$、水平 D、$s=\log D/\log Z$，下筛和上筛的主项分别是
$$
        B g_m f_-(s)/u,\qquad B g_m F_+(s)/u.
$$
这里 $f_-,F_+$ 只表示线性筛函数。误差有一致的 $o(Bg_m)$ 和至多
$\sum_{v\le D,\ v\mid\prod_{\ell<Z,\ell\nmid N}\ell}|R(mv)|$。
本稿只用固定紧区间内的正 u 与 $s>1$。这是因为筛密度是 $g_\ell$，删去整除 N 的素数只减小维数一所需的局部逆乘积，Mertens 公式给出上述 B。所用归一化满足
$$
 0\le f_-\le1\le F_+,\quad
 f_-(s)=0\ (s\le2),\qquad F_+(s)=2e^\gamma/s\ (1\le s\le3),
$$
$$
  (s f_-(s))'=F_+(s-1)\ (s>2),\qquad
  (s F_+(s))'=f_-(s-1)\ (s>3).
$$
普通水平取 $D=N^{1/2}/(m L^C)$，C 充分大。按 [Bombieri–Vinogradov 定理](https://arxiv.org/pdf/2006.07088#page=1) 对两个端点求差，只要每个最终模数的分解重数有界，所用绝对误差总和便是 $o(H)$。取实际 P 或素数定理的积分作主项只差 $o(H)$ 的可和误差，因为 $\sum_{v\le N}1/\varphi(v)\ll L^2$ 且素数定理有任意固定对数节省。

## 3　先指定一枚可见素数，再作两次分解

令 q 为指数 $\theta=\log_N q\in[1/6+2\xi,1/6+3\xi]$ 的素数，$q\nmid N$。置
$$
 \lambda=1/2-\theta,\quad a=\lambda/2-\xi,\qquad y=.06,\qquad v=.04 .
$$
注意 $a<\beta<\theta$。按最小素因子作精确分解
$$
       S_q(N^a)=S_q(N^y)-\sum_{N^y\le r<N^a} S_{qr}(r),             \tag{3}
$$
r 取素数。对首项用普通下筛。对和内各项用普通上筛，唯独当 $t=\log_N r\in I=[.0675,.070]$ 时，先作第二次分解
$$
                S_{qr}(r)=S_{qr}(N^v)-\sum_{N^v\le l<r} S_{qrl}(l). \tag{4}
$$
l 取素数。右边首项用普通上筛，和内用普通下筛。所有筛扩展素数都小于最后指定的素数。因此在每个分支的最终模数中，q 或 $q,r$ 或 $q,r,l$ 依次为最大的指定素因子。各分支求和不会出现无界分解重数。

先不用额外分布。对 t 在 I 中有 $(\lambda-t)/t>3$。因 $a<\lambda/2$，(3) 的普通上筛水平对充分大 N 也足够。按筛函数的两个微分式，
$$
 \frac{F_+((\lambda-t)/v)}v
 -\int_v^t f_-\!\left(\frac{\lambda-t-u}u\right)\frac{du}{u^2}
                  =\frac{F_+((\lambda-t)/t)}t ,
$$
$$
 \frac{f_-(\lambda/y)}y
 -\int_y^a F_+\!\left(\frac{\lambda-t}t\right)\frac{dt}{t^2}
                  =\frac{f_-(\lambda/a)}a\ge0 .
$$
这说明只用普通水平时，(4) 未改变原来的筛法主项。这里对 r、l 的倒数权求和按 Mertens 公式换成 $dt/t,du/u$。全部积分参数在固定紧区间，移动端点可按一致 Mertens 误差处理。实际水平中的 $L^{-C}$ 也只影响 $o(1)$。上述主项按 $B g_q$ 归一化；分布余项在全部 q 上一并处理，未声称每个 q 的计数都准确。

## 4　三因子分布的具体用途

仅在 (4) 中 $u=\log_N l\in J=[.0445,.045]$ 时改用 $D=N^{.5006}/(qrl)$。这部分在 (3)、(4) 两次取负后为正号，故提高下筛水平带来正增益。

将 I、J 各分成宽 $.000025$ 的小格，格右端点各加 $.000005$ 后记为 $T,U$。在每个端点 $x=N/3,2N/3$ 下，取
$$
 \delta=.0007,\qquad Q_1=x^{.5007-T-U},\qquad Q_2=x^U,\qquad Q_3=x^T.
$$
实际有
$$
 .028<U<.0451,\qquad .1084-U<T<.0972-.6U .
$$
所以 [Maynard 定理 1.2](https://arxiv.org/pdf/2006.08250#page=3) 的三组水平和所有严格不等式均满足。筛扩展整数记为 b，给该定理的三个因子依次是
$$
                     qb,\quad l,\quad r.
$$
前者至多 $N^{.5006-t-u}\le N^{.50066-T-U}$，其余二者的指数也各有至少 $.000005$ 的余量，因此足以容纳 $x=N/3$ 的固定比例损失。嵌套上确界中的第一个单位剩余类取 $N\bmod (qbl)$，与 r 无关，第二个取 $N\bmod(qblr)$。两者相容，允许 N 随尺度变化。固定格内给定 $qb,l,r$ 后，q 是 $qb$ 的最大素因子，故无重复计费。格数固定，全部改动项的绝对误差总和仍为 $o(H)$。没有使用任意模数到 $.5006$ 的分布假设。

由此每个 q 的主项额外获得
$$
 G(\theta)=\int_I\frac{dt}{t}\int_J
  \left[f_-\!\left(\frac{\lambda+.0006-t-u}u\right)
        - f_-\!\left(\frac{\lambda-t-u}u\right)\right]\frac{du}{u^2}.
$$
两个自变量都在 $(4,5)$。为给出显式下界，注意
$$
 F_+(4)=\frac{e^\gamma}2
     \left(1+\int_2^3\frac{\log(x-1)}x\,dx\right)
 \ge\frac{e^\gamma}2\left(1+2\log(3/2)-2/3\right)>1.01 .
$$
这里用了 $\log(1+t)\ge 2t/(2+t)$ 及 $1.77<e^\gamma<2$，后一粗界例如由 $H_{100}-\log101<\gamma<H_{100}-\log100$ 得到，$H_{100}$ 为调和和。因 $F_+$ 递减，$4<s<5$ 时 $f_-'(s)=(F_+(s-1)-f_-(s))/s>.002$。因此
$$
 G(\theta)\ge
  \frac{.0025\cdot .0005\cdot .002\cdot .0006}{.070\cdot .045^3}
                  >2.35\cdot10^{-7}.                              \tag{5}
$$

将筛限从 $N^a$ 抬到 z 的损失至多
$\sum_{N^a\le r<z}S_{qr}(N^v)$。因 $r<z<q$，分解重数仍有界。用普通上筛，参数 $(\lambda-t)/v>3$，故 $F_+\le F_+(3)<4/3$。由 $a>.16$ 及 $\beta-a\le3.5\xi$，损失主项除以 $B g_q$ 至多
$$
      \frac{4}{3v}\log(\beta/a)
            \le\frac{4\cdot3.5\xi}{3\cdot .04\cdot .16}
            <730\xi=1.46\cdot10^{-7}.
$$
对 q 合并后，$\sum_q g_q$ 趋于 $\log((1/6+3\xi)/(1/6+2\xi))>0$。与 (5) 比较得到 $\sum_q S_q(z)\gg H$。每个 n 只有有界多枚这样的 q，且这些 q 均可见。因此
$$
       \mathcal R=\{p\in\mathcal P^+: P^-(N-p)\ge z\},
                       \qquad |\mathcal R|\gg H .                 \tag{6}
$$
正是首因子 q 保证了非空，不用估算并扣除空标签数量。

## 5　从粗糙行到平均查询和有符号列

可同时处理任意 $0\le c_d\le1$，只要 $\sum_{d>1}c_d\log d\le A$。对 $\mathcal R$ 中的行，任何 $d>1$ 且 $d\mid n$ 都有 $d\ge z$。当 $z\le d\le N^{1/3}$ 时，它必是素数，因为 $z^2>N^{1/3}$。用普通水平对 $S_d(N^{.04})$ 上筛，d 是扩展模数的最大素因子，故即使 $c_d$ 依赖 N，也有
$$
 \sum_{p\in\mathcal R}\sum_{\substack{d\mid n\\z\le d\le N^{1/3}}}c_d
       \ll H\sum_{\substack{d\ge z\\d\ \mathrm{prime}}}
                 \frac{c_d}{d-1}+o(H)
       \ll \frac{HA}{zL}+o(H).
$$
更长的 d 不要求平方自由，直接用 n 的倍数计数，合计至多 $3N^{2/3}A/L=o(H)$，其中 $A\le zL$。因而取 $A\le c zL$、c 充分小即可使全部命中损失低于 (6) 的任意预定小比例。

对 (1) 取 $c_d=\min(1,(-w_d)_+)$。逐行有
$$
 (1-f(n)^2)_+\le 2\min(1,(1-f(n))_+)
            \le2\sum_{d\mid n,\ d>1}c_d .
$$
对 (2) 取 $c_q$ 为全零路径查询过 q 的概率，其余为零。若全零路径没有查询 n 的任何素因子，则实际路径与它相同。由非负输出和并集界，
$$
      (1-(\mathbb E Y_p)^2)_+\le 2\sum_{q\mid n}c_q .
$$
分别求和即得 (1)、(2)。整个提升依赖公开线性筛、Bombieri–Vinogradov 与上述三因子估计。给出的指数是显式的，常数 c、$c'$ 与充分大的起点没有数值化。
