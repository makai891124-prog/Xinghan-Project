# 逐点联合下界导出的无条件例外数

## 一　结论

记 \(E(N,w)\) 为第十轮 r10bridge.md 定义的活跃能量，窗口是 \(N/3<p\le 2N/3\)，\(w\) 是任意合法实权重。写 \(H_N=N^2/(\varphi(N)\log^2N)\)。结合 r11blue.md 与 r11red.md 第八节，手写论证得到绝对常数 \(c,C>0\)，使
\[
 \#\{N\in[X,2X)\text{ 偶}:\exists w,\ E(N,w)< c H_N\}
                  \ll X^{.978}(\log X)^C.                                     \tag{1}
\]
尤其在此例外集外，当 \(X\) 充分大时，原题允许的任意有理权都不可能把剩余预算压到 2 以下。结论对全体偶数计数。不需要对某个中心假设 GRH，也不要求它有素数配对。第七轮的奇偶分层结果分别控制三因子和四因子层，带任意对数幂节省。本结论只控制总能量，改以固定幂节省估计例外数。

这不是所有合格中心的结论。例外个数即使只剩 \(O(\log\log X)\)，仍可能包含无限多个合格中心。也不能假定满足题面局部 GRH 的数在偶数中占给定比例。

## 二　沿导子拆开

取固定 \(1/2<\theta<1\)，\(Q=(2X)^\theta,\ L=\log X,\ R=X^{1/2}/L^B\)，\(B\) 充分大。用 \(I=I_N=(N/3,2N/3]\)。一律只考虑平方自由模数 \(m\le Q\) 的可逆剩余类 \(a\)。定义
\[
 E_m(I,a)=\#\{p\in I:p\equiv a\bmod m\}
                 -\frac1{\varphi(m)}\int_I\frac{dt}{\log t},
 \qquad
 \varphi(m) E_m(I,a)=\sum_{d\mid m}\varphi(d) F_d(I,a).
\]
对 \(d=1\)，\(F_1\) 就是素数计数与积分的误差。对 \(d>1\)，
\[
 \varphi(d)F_d(I,a)=\sum_{\chi\bmod d}^{*}\overline{\chi(a)}
                      \sum_{p\in I}\chi(p).
\]
这是特征正交与唯一原始导子分解。因 \(p>X/3>Q\)，从 \(d\) 提升到 \(m\) 不损失素数。小导子 \(d\le R\) 的部分记为 \(S_m\)，其余记为 \(T_m\)，两者均已除以 \(\varphi(m)\)。

平方自由性使得若 \(m=dk\) 则 \(\varphi(m)=\varphi(d)\varphi(k)\)。由 \(\sum_{k\le Y}1/\varphi(k)\ll\log(2Y)\)，先按 \(k\) 求和，再对 \(F_d\) 用因子反演，得
\[
\begin{split}
 \sum_{m\le Q}\max_{a,I}|S_m(I,a)|
 &\ll L\sum_{d\le R}\max_{a,I}|F_d(I,a)|\\
 &\ll L^2\sum_{s\le R}\max_{a,I}|E_s(I,a)|\ll X/L^5 .
\end{split}
\]
第二步用 \(\varphi(d)F_d=\sum_{s\mid d}\mu(d/s)\varphi(s)E_s\)。求和估计也可直接由 \(k/\varphi(k)=\sum_{h\mid k}\mu^2(h)/\varphi(h)\) 及绝对收敛的欧拉乘积得到。最后一步使用 [Bombieri–Vinogradov 定理 20.6](https://mathdept.byu.edu/~nick/ucla/205a/205a-notes.pdf#page=89) 的最大前缀版本，部分求和去掉对数权。素数幂在全部小模数上的总误差至多 \(O(R\sqrt X L^2)\)，增大 \(B\) 即可。所有 \(I\) 都在 \((X/3,4X/3]\) 内。

## 三　大导子取均方

置
\[
 D^+(N)=\sum_{\substack{m\le Q\\(m,N)=1}} |T_m(I_N,N)|,
\]
保留平方自由限制。用柯西不等式，平方代价至多 \(Q\) 乘各项平方和。固定 \(m\) 和可逆剩余类，\(N\) 至多有 \(2X/m\) 种。为处理变化的 \(I_N\)，对含 \([1,2X]\) 的最小二进整数块作逐层二分。每个整数区间由 \(O(L)\) 个互不重叠的块拼成。每个块 \(J\) 预先将系数截到 \((X/3,4X/3]\) 内的素数。再次用柯西不等式，用 \(O(L)\) 倍的所有块的平方和同时控制每个区间的平方。对同一模数在全体可逆类上用 Parseval，不同原始特征提升后互异。由此
\[
 \sum_{X\le N<2X}D^+(N)^2
 \ll QXL\sum_J\sum_{m\le Q}\frac1{m\varphi(m)}
      \sum_{\substack{d\mid m\\d>R}}\sum_{\chi\bmod d}^{*}|S_J(\chi)|^2,
 \qquad
 S_J(\chi)=\sum_{\substack{p\in J\\X/3<p\le4X/3}}\chi(p).
\]
这一步把不同区间的最大值移到了特征正交之前。不能对每个类挑完不同区间后直接套 Parseval。

先对 \(m\) 求和，代价
\[
 \sum_{d\mid m,\ m\le Q}\frac1{m\varphi(m)}
      \le\frac1{d\varphi(d)}\sum_{k\ge1}\frac1{k\varphi(k)}
      \ll\frac1{d^2}\frac d{\varphi(d)} .
\]
按 \(D<d\le 2D\) 分组，使用 [Bombieri–Davenport 乘法大筛，定理 3](https://kskedlaya.org/18.785/largesieve2.pdf#page=1)。每层所有块的系数平方和总共至多 \(2X\)，所以这一层、这一组对去掉 \(QXL\) 后的贡献至多
\[
         O\big((1+X/D^2)X\big).
\]
所有层与所有导子组相加，得到
\[
              \sum_{X\le N<2X}D^+(N)^2\ll QX^2 L^{2B+3}.                  \tag{2}
\]
因为 \(D_\theta(N)\le D^+(N)+O(X/L^5)\)，对任何固定 \(\epsilon>0\)，满足 \(D_\theta(N)\ge\epsilon H_N\) 的个数为 \(O_\epsilon(X^\theta L^{2B+7})\)。实际上令 \(\epsilon=1/L\) 也只再损失两个对数。取 \(\theta=.978\)，联合下界的常数设为 \(c_*\)，取 \(c=c_*/3\)，即得 (1)。若只采用已独立核对的 .980 或 .985 版本，(1) 的指数也可直接替换。

## 四　对剩余例外能说什么

所有低能量中心必须在大导子部分给出 \(\gg H_N\) 的绝对偏差。这里每一个相关导子均大于 \(R\)，与 \(N\) 互素。题面局部 GRH 限制导子整除 \(N\) 的特征，两批非平凡导子没有交集。大筛给的是跨中心的平方总预算。它允许一个特定中心占有高于均值很多的份额。要消除例外需要对这些中心增加新证据，或者用到比绝对偏差弱得多的带符号条件。

Exceptional.lean 核验逐层平方计费、例外数收尾和互素乘积分母分解。导子分拆、区间分解、解析定理及其组合仍是手写论证。
