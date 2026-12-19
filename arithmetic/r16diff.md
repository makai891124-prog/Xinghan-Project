# 从和改成差，考察没有连回零的点

本稿延续[中央窗口](r16local.md)列明的全部外部输入，额外假设 Plenty 时另行标出。素数分布推导只在纸面上完成。有限图的并集与计数见 [ParentUnion](lean/ParentUnion.lean)。

## 1　无需估计的部分

用[峰与分量](r16hard.md)的记号。令 $P_B(y)=\{r\le B:r\to y\}$。对 $m\in F(B)$，记 $C_m$ 为高度 B 时它所在的整个分量。该分量没有点可以下降到零，否则 m 与零无向相连。于是
$$
 \bigcup_{y\in C_m}P_B(y)=C_m\setminus E(B),\qquad
 \sum_{m\in F(B)}\left(\left|\bigcup_{y\in C_m}P_B(y)\right|+
                    |C_m\cap E(B)|\right)\le |U(B)|.
$$
理由是每个非终点至少有一名孩子，且所有孩子和所有未越界的父点都在同一分量。不同孩子可共用同一父点，该父点只算一次。每个 $C_m$ 至少有一个终点。由此若 $x\le B$ 没能在高度 B 内无向连到零，则 $|P_B(x)|<|U(B)|$。等号已经足以迫使连通。比简单鸽笼法多保留了终点占据的位置。

## 2　固定差上的纸笔推导

令 $D(m)=\#\{q:3\le q\le5m,\ q,q+2m\text{ 都为素数}\}$。每个 q 给出不同的父点 $r=m+q\le6m$。沿用中央窗口稿的 $S,\vartheta,E_k$。在该稿同一组外部解析命题下，存在固定 $c_1>0$，对每个固定正整数 k、每个 $\epsilon>0$ 及充分大 Y，
$$
 A\subseteq\{m\in[Y,2Y]:D(m)<c_1 S(2m)m/\log^2 m\}
 \quad\Longrightarrow\quad E_k(A)\ge |A|^{2k}Y^{-\vartheta-\epsilon}.       \tag{1}
$$

取 $X=100t,\ 2m=20t+d,\ 0\le d\le X/\log^4 X$。将左变量设为 $u=q$，右变量为 $v=q+2m$。只在每项的分解端截断，分别用 $I=[40t,48t)$ 和 $J=[60t,68t)$。右截断拉回恰好是 $u\in I-d$。两组位置仍处于各自原轮廓平台内，$3\le u\le5m$。将右分解端移回共用区间 I 时费用至多 $O(d\log^2 X)$。在 I 内直接用逐点符号界，所以物理侧上界是 $C\log^2 X(D(m)+2d)$。

模型一侧用 $v=u+2m$ 或 $u=v-2m$。两种同余平均都给相同的主项，因为对正整数 l 有
$$
 \sum_{a\bmod l,\ (a,l)=1}c_l(a\pm2m)=\mu(l)c_l(2m).
$$
将 Ramanujan 和展开后，每个单位频率上的内和即 $\mu(l)$，另用 $c_l(-h)=c_l(h)$。轮廓经平移的变差仍然有界，与中央窗口稿一样按进度类和子区间分部求和，得到每项 $S_Q(2m)(8t u_i v_i+O(X/\log X))+o(X)$。这里 $2m\asymp X$，所以同一截断尾估计仍适用。按相同参数选择，低计数使真实值减模型小于 $-c'X$，两常数均可取固定正值。

最后的 Fourier 反演中，差取代和只会让一端的实序列变为共轭频谱，不影响绝对值。对本小段内任意候选子集 B，先作 $2B=\{2m:m\in B\}$，再平移成 $X+2B\subset[X,2X]$。乘二和平移都保持等和元组数，只有平移保持逐点频谱模长。因此从一开始就用 $2B$ 的傅里叶和，对它平移后再用 [Droll 命题 5.1(1)](https://hexagonmath.org/pdf/2611.01394v1#page=19)。若有效规模 $\ge X^a$，$\vartheta<a<\min(1/6,\vartheta+\epsilon)$，则求和误差为 $o(X|B|)$ 矛盾。取 t 从 $\lfloor Y/10\rfloor$ 起，步长 $\lfloor Y/(100\log^4(20Y))\rfloor$，直至覆盖两倍区间，取最密的一段吸收对数损失，得 (1)。

## 3　同时限制和与差

另加 [Plenty](r14hard.md) 的所有固定阶输入。中央窗口稿 $k=1$ 及 $S(n)\gg1$ 给出 [LowInput](lean/PeakDensity.lean) 所需的某个正 c 及任意 $\theta>\vartheta$，因为全区间计数至少等于中央计数，二幂求和并调整有限首段即可。由 thin 得 $|U(B)|\ll_\theta B^\theta$。固定 $\vartheta<\theta<1$。若 m 在高度 $6m$ 以内仍不能连回零，则
$$
 D(m)\le|P_{6m}(m)|<|U(6m)|\ll_\theta m^\theta.
$$
此外 $m\in U(m)$，从而 $R(2m)\le2|U(m-1)|$。故所有这种 m 充分大后必须同时在两个不同的稀少集合中，一边是和 $2m$ 的素数表示不足，另一边是差 $2m$ 的素数表示不足。即使不采用本稿差的谱估计，和的估计已能给这些点的同阶数量上界。两种障碍的交集没有据此获得指数相乘的改进。

若另能在每一个不能降零的 x 的旧分量上证明 $H(x)\ll x^\beta$，$\beta<196/225$，可在 $(29/225,1-\beta)$ 中选取 $\theta$，据 success 推出全图连通。上面的父点估计并未给出这个逐点前提。对固定 m，(1) 也不能保证有无穷多对差为 $2m$ 的素数。无向连通仍须与首次合并是否可能分开讨论。
