# 沿等差数列检查异常中心的聚集

沿用 [前缀定理](r19red.md) 的全部记号和解析输入。这里另记步长为 r，步长规模为 R。结论同时控制每个剩余类，即使剩余类在看到真实异常中心后再选也成立。不能任意预先固定一根大步长，因为可能恰好选到被删去的步长。

## 1　量词

取固定 $A,B,F>0$，置
$$
 h=2A+B+2F+20,\qquad g=4h+20,\qquad C=2g+8.
$$
另取 $0<\xi<.05$ 固定。设 $1\le R,D$，$D\le X^{3/4}$，$RD\le \min(X^{1-2\xi},Y/L^C)$，其余条件同前缀定理第 1 节。则在任意所给区间 $\mathcal I$ 内，除 $O(R/L^A)$ 个 $r\in[R,2R]$ 外，对所有剩余类 $b\bmod r$ 同时成立以下结论。

在 $\mathcal I$ 内满足 $N\equiv b\bmod r$ 的偶数中，除 $O(Y/(rL^A))$ 个 N 外，每个 N 至多有 $O(D/L^B)$ 个与 N 互素的待测 d 不满足 [前缀渐近式 (1)](r19red.md)。多项对数次的试验可同时取并集，按试验次数相应提高 A、B 即可。

## 2　分别平移与步长

先取 $Y\le X^{1-\xi}$，其余情形最后分段加总矩估计。短区间输入取更小的固定余量 $\min(\epsilon,\xi)/3$，仍满足其长度条件。取前缀稿第 3、5 节的好块以及统一模型残差 $F_J$，精度参数取 $U_0=5g+100$。固定好块、步长与前缀，置
$$
 U(N)=\sum_v\psi_{J,d}(v) F_J(N-dv),\qquad
 f(\alpha)=\widehat F_J(\alpha),\qquad w(\alpha)=\widehat\psi_{J,d}(\alpha).
$$
按照前缀稿第 4 节设频率格质量 $m_i$，对每个正整数 $n\le4RD$ 令 $s_n$ 为所有平移的长度 n 等距点组能取得的最大质量。这里 $M=\sum m_i\ll L^2$，$\rho=\max m_i\ll L^{-2U_0}$。序列 $U(b+rm)$ 关于 m 的 Fourier 变换等于
$$
   \frac1r\sum_{k=0}^{r-1} e(-b(\alpha+k)/r)
                  f((\alpha+k)/r)\, w(d(\alpha+k)/r) .
$$
由 Parseval 和 Cauchy，
$$
 \sum_{N\equiv b(r)}|U(N)|^2
 \le r^{-2}\int_{\mathbb T} A(\alpha)B(\alpha)\,d\alpha,\quad
 A=\sum_{k<r}|f((\alpha+k)/r)|^2,\quad
 B=\sum_{k<r}|w(d(\alpha+k)/r)|^2 .
$$
记 $u=(r,d)$。函数 B 的周期可取 $u/d$，因为 $u\equiv dk_0\bmod r$ 对某个整数 $k_0$ 成立。于是 A 可以替换为其在平移 $ju/d,\ 0\le j<d/u$ 上的平均。平移后的点是
$$
                 \alpha/r+(kd+ju)/(rd).
$$
分子 $kd+ju$ 在 $[0,rd)$ 内不重复，故该平均至多 $(u/d)Y^2s_{rd}$。又 $\int B=r\|\psi_{J,d}\|_2^2\ll r(Y/D)L^6$。由此
$$
        \max_{b\bmod r}\sum_{N\equiv b(r)}|U(N)|^2
        \ll \frac{Y^3 L^6}{rD^2}\,u s_{rd}.                       \tag{1}
$$
每个步长与前缀都可以独立选择剩余类。

## 3　大公因数与重数

由前缀稿式 (2) 依次应用于 $[RD,2RD]$ 和 $[2RD,4RD]$，取 $T=L^{2g+4}$，得 $\sum_{n\in[RD,4RD]}s_n\ll RD/L^g$。用 $s_n^2\le M s_n$ 及 $\sum_{n\le4RD}\tau(n)^2\ll RD L^3$ 得
$$
       \sum_{r,d} s_{rd}
       \le \sum_{n\in[RD,4RD]}\tau(n)s_n
       \ll RD L^{(5-g)/2}.
$$
这里约数平方的和可直接展开为两个约数的最小公倍数的倒数和，按两约数的公因数分组后至多付三个调和和。

公因数 $u>L^{h+2}$ 的二元组至多 $O(RD/L^{h+2})$ 个，直接用 $u$ 的倍数个数上界相乘并求和。对这些二元组舍去 (1)，用逐项界 $|U(N)|\ll(Y/D)L^4$。因 U 仅支撑在长度 $O(Y)$ 上，对任意 b 有 $O(Y/r)$ 个非零项。其余二元组用 (1)。由于 $h+2+(5-g)/2\le-h$，得到
$$
 \sum_{r,d}\max_b\sum_{N\equiv b(r)}|U(N)|^2
               \ll (Y^3/D)L^{6-h}.
$$

按前缀稿第 4 节对全部块用 Cauchy，坏块总贡献对每一 $\mathcal I$ 内的 N、d 仍为 $O(VL^{4-U_0})$。得到统一模型版
$$
 \sum_{r,d}\max_b\sum_{\substack{N\in\mathcal I\\N\equiv b(r)}}
 \left|\sum_v\psi_d(v)\big(\Lambda_*(N-dv)-C_X(N-dv)\big)\right|^2
                    \ll Y D V^2 L^{6-h}.                         \tag{2}
$$
若 $Y>X^{1-\xi}$，分成长度 $\asymp X^{1-\xi}$ 的段，$RD\le X^{1-2\xi}$ 保证每段仍有足够余量，直接相加得到 (2)。这一步在取例外步长之前进行。

模型主项是逐个 N、d 成立的。由 (2) 知将每个 r 最差剩余类中的坏 $(N,d)$ 对数对 r 求和，结果至多 $O(YD L^{6-h+2F})$。违反第 1 节的每个步长都至少贡献量级 $YD/(RL^{A+B})$，故此类步长数为 $O(RL^{-A})$。这就证明了所述量词。

## 4　对实测能量与奇偶误判的影响

对任意 $Y\ge X^{1/3+\epsilon}$ 的中心段，若 $R\le YX^{-1/4-\epsilon}$，除 $O(R/L^A)$ 个步长外，每个剩余类中至多 $O(Y/(rL^A))$ 个偶 N 不满足 [前缀稿第 8 节的能量与误判界](r19red.md)。其中 $f=1$ 给出全部合法权同时成立的纯三因子下界 $\gg H_N$。该命题采用的隐常数可依赖 $\epsilon$。

为核对尺度，原来的 x 轴带改为 $[X^{.25-\epsilon/4},X^{.25-\epsilon/8}]$，取 $D_j=1.2\sqrt X\,s^j$，$1\le s^j\le X^{\epsilon/8}$。轴箱首最大只有 $O(X^{.25+3\epsilon/8})$，故所有 $R D\ll X^{1-5\epsilon/8}$ 且 $RD\ll YX^{-5\epsilon/8}$。取 $\xi=\epsilon/8$，两界保证本稿第 1 节适用。

x 的比例箱仍有 $\gg_\epsilon L$ 个，可用 j 的数量仍有 $\gg_\epsilon 1+\log(M_N/f)$ 个。全部单点前缀和 $d=1$ 试验可合并例外。第 8 节后续的去除坏轴、标签复用、二禁类上筛及读数恒等式均只在单个 N 内进行，不因中心限于剩余类而改变。

同理，若 $R\le Y X^{-1/3-\epsilon/2}$，则 [前缀稿第 7 节的八行最短证书](r19red.md) 也服从上述步长及剩余类的双层例外结论，因为最大前缀只到 $O(X^{1/3})$。单个预定的大步长和孤立的坏中心仍然不在本论证的排除范围内。
