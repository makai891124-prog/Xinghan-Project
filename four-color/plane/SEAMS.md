# 分开以后，怎样找到同一行读数

这是[两棵树与方向开关](TREES.md)和[固定窗口的限度](CORRECTION.md)之后的一次正向尝试。前一篇只保留短片段出现了几次。这里保留**哪些片段真的闭合到同一个分叉**，即便两端隔得很远。

## 把一条边换成一排出口

还是用三张标签 0、1、2。两张相同不能合，两张不同合出第三张。给两位读者同一行卡片，各自按自己的一棵二叉树合并。

上面一棵树有一段连续的叶子，正好合成一张 $a$。下面一棵树的同一段可以分成 $r$ 棵相邻的小树，各合成一张，依次记成 $u=(u_1,\ldots,u_r)$。它们在下树里不必有同一个直接父结点。

| 在哪里检查 | 已知的输入 | 要求存在什么 |
| --- | --- | --- |
| 内部 $I(u,a)$ | 同一段的上下两个分法 | 一行内部卡片，让上树合出 $a$，下树依次合出 $u$ |
| 外部 $O(u,a)$ | 那一段已经收缩 | 同一份前缀 $p$ 和后缀 $q$，使上树读 $p,a,q$，下树读 $p,u,q$，合到相同的根 |

[TreeGraft](TreeGraft.lean) 至 [TreeInterface](TreeInterface.lean) 证明了

$$
\text{原来两棵树有共同读数}\quad\Longleftrightarrow\quad
\exists u,a,\ I(u,a)\land O(u,a).
$$

这对任意 $r$ 成立。把 $a$ 与 $u$ 拼在一起共有 $r+1$ 个边界位置。两边分别能找到一份读数，仍须检查这 $r+1$ 处能否同时对齐。

记这一段有 $s$ 片叶子，外面还有 $t$ 片。给 $u$ 添一棵有 $r$ 片叶子的树，把它合到 $a$，称作封口。在内侧下树装这棵树，得到 $s$ 片叶子的普通树对。在外侧上树装它，得到 $t+r$ 片叶子的普通树对。若 $t>0$ 且 $s>r$，两题都严格小于 $s+t$。因此若原题是最小失败例，**每一种**封口在内侧、外侧分别都得可行，读数可以不同。见 [TreeCapping](TreeCapping.lean) 与 [TreeTwoSeam](TreeTwoSeam.lean) 的 `smaller_caps`。

$r=1$ 时靠整体改名就能对齐。$r=2$ 时加上根恰好三种标签各一次。把一边的两张不同卡片改名，第三张也会自动对齐。这给出了双向拆分 `two_seam`。

## 改一张卡片，沿边界交替记正负号

固定两种标签 0 和 1 为可改动的标签。2 留在原处。对于任意一张计数表 $f$，令 $Df$ 这样计算。按顺序读一行 $x$，每次只把一处 0 换成 1 或把 1 换成 0。给得到的各行查表，把查到的数一加、一减、一加地合起来。遇到 2 就略过，它也不消耗正负号。

例如

$$
(Df)(0201)=f(1201)-f(0211)+f(0200).
$$

原来的行可以完全不可行。记 $\sigma(x)$ 为这一行里 0 和 1 共出现偶数次时取 $+1$，奇数次时取 $-1$。读两段时，第二段的第一个符号由第一段决定。

$$
(Df)(xy)=D_p[f(py)]\,(x)+\sigma(x)\,D_q[f(xq)]\,(y).
$$

为理解这个操作为什么有用，设 $L,R$ 是左右孩子各自的三项计数表。把它们合成一张表 $B$ 时，比如根为 0，$B(0)=L(1)R(2)+L(2)R(1)$。记 $\delta L=(L(1),L(0),0)$，$SL=(-L(0),-L(1),L(2))$。对每种根直接展开两项乘积，有

$$
\delta B(L,R)=B(\delta L,R)+B(SL,\delta R).
$$

这就是 [TreeDerivation](TreeDerivation.lean) 的 `fork_rule`。子树能读通时，叶子上的 $\sigma$ 等于根标签的符号。用上面的拼接式做归纳，就能把根上的一次改动传给树的所有叶子。[TreeDerivative](TreeDerivative.lean) 证明了单棵树的公式，[TreeForestSignal](TreeForestSignal.lean) 证明同一公式能穿过整排小树。

还有一个关键点。同样长的所有行上，$\sum_x (Df)(x)g(x)=\sum_x f(x)(Dg)(x)$。每个单点改动都能反向走回去，改动点之前的符号完全相同。故在两页共同读取的那一排，改动可以从一页移到另一页。见 [TreeDual](TreeDual.lean)。

## 接到真实的两侧计数上

设 $W(u,a)$ 是一侧的完整实现数。内侧按实际的内部卡片行计，外侧按前缀、后缀和共同根计，两边都用整数。固定 $a$ 改动 $u$，最终得到

$$
D_v[W(v,a)]\,(u)=\delta[W(u,\cdot)]\,(a)
\quad\text{当 }\sigma(u)=\sigma([a]).
$$

[TreeInsideCount](TreeInsideCount.lean) 让改动穿过内部共用行。外侧需要多做两步。如果 $H(p,u,q;b)$ 是一棵树读通并合到 $b$ 时的 1，否则为 0，按前、中、后三段展开得到

$$
D_u H=\sigma(p)(\delta_b H-D_p H)-\sigma(u)D_q H.
$$

对共用的 $p,q,b$ 求和时，右侧每一项都能从下树移到上树。原因是 $\delta$ 在两种标签之间对称，$\sigma(p)$ 也不受单次改动影响。上树中间的位置是 $[a]$，它和 $u$ 的符号相同。见 [TreeFlanks](TreeFlanks.lean)、[TreeTransfer](TreeTransfer.lean)、[TreeOutsideCount](TreeOutsideCount.lean) 和 [TreeTwoFlanks](TreeTwoFlanks.lean)。

[TreePortLaw](TreePortLaw.lean) 把非负性、正值与可行性的双向关系、标签改名和上面这条等式放在一起。形式化中没有假定这张表非空。空表也满足等式，正是因此还要用严格更小的封口题。

## 三个出口必能拼上

把根写在最后。比如 $0101$ 表示 $u=010$ 且 $a=1$。对 $u=000,a=1$ 使用公式，得到

$$
W(1001)+W(0011)=W(0101)+W(0000).
$$

假设两种三叶封口都能通过。先合头两张，它们必须不同。用标签改名，两种可能写成 $0101$ 或 $1001$。先合末两张，则是 $0101$ 或 $0011$。如果 $0101$ 没有出现，另外两种都必须出现。如果出现了，等式左边至少一项正。于是三个指定位置里每侧至少占两个，两侧必有交集。

这是 [TreeThreeForms](TreeThreeForms.lean) 和 [TreeThreeSeam](TreeThreeSeam.lean) 的论证，给出 `remove_short`。当 $1\le r\le3$，$t>0$ 且 $s>r$，只要严格更小的普通问题都成立，就能拼回原题。

## 四个出口与五个位置

这时还有一步。[五边形上的两个圈](CIRCLE.md)证明，$r=4$ 时，只要 $t\ge2$ 且 $s\ge6$，也能靠严格更小的普通问题保证拼回去。若一侧只剩一个内部位置，必须再解释单个五度点。表格的交替等式本身容许两个完全错开的支持集。

运行 `python -B tree_seam.py` 可以核对具体的计数和带符号等式。实验没有生成 Lean 输入。作为历史背景，[Gonthier 的说明第 8 页](https://www.cl.cam.ac.uk/~lp15/Pages/4colproof.pdf#page=8)回顾了短环可约与单五边形例外，[On the Birkhoff–Lewis Equations](https://uwaterloo.ca/combinatorics-and-optimization/sites/default/files/uploads/documents/daniel-m.pdf#page=5)介绍了以边界计数研究分离的做法。这一组文件用有序树的读数直接推导，适用的切口由 `Seam` 指定。没有把一般平面图的所有分离都等同为这种切口。

[回到主路线](README.md) · [继续看五边形](CIRCLE.md)
