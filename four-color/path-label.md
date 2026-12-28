# 升到全部路径后，仍有一位读数不能丢

**星汉计划 · 观测与四色 · 第十四次推演**　2026 年 12 月

马凯提出问题与观测视角，OpenAI Codex 协助推演、Lean 4 形式化与复核。

[研究首页](README.md) · [两半的来历](time-splice.md) · [两种交界读数](two-gates.md) · [回到十二项](twelve-defect.md) · [十二项原问题](twelve-defect.md) · [Lean 入口](Lean/Study.lean)

“这条路从哪一半来”听起来是一个与历史有关的问题。我们可以把历史消掉，留下一个只依赖当前交界的符号。以下仍假设整盘无出口，而且起始层的某一入端 $a$ 恰占全组一半。

## 如何定义这一位

对第 $k$ 步的入端 $b$，令 $\lambda_k(b)=1$ 当且仅当存在一条从 $a$ 出发的规范轨迹，在这一步读到 $b$。只给真正出现过的读数解释这个符号。

任何一份当前实现都能沿规范运动找回一个出发实现，见 [`onto`](Lean/FourteenGateMarkCover.lean#L64)。所有给出相同 $b$ 的出发实现都属于同一半，见 [`read`](Lean/FourteenGateMarkCover.lean#L77)。所以看到 $b$ 就能知道来自哪一半。每层两种标签覆盖的实现数仍然精确相等，见 [`same_size`](Lean/FourteenGateMarkResult.lean#L67)。

## 任意改道为什么也得服从它

取当前帧 $f$ 和任意能接在其后的 $g$。沿一条到达 $f$ 的规范轨迹多走一步，得到 $g'$。虽可能 $g'\ne g$，却必有 $L(g')=R(f)=L(g)$。因此

$$
\lambda_{k+1}(L(g))=\lambda_k(L(f)).
$$

见 [`carry`](Lean/FourteenGateMarkResult.lean#L56)。这就把规范过程转成了每一个许可交接都遵守的规律。对十步中每一帧只要求属于相应层的同一五位组，相邻帧满足交接条件，得到

$$
L(f_0)=a\quad\Longleftrightarrow\quad L(f_{10})\ne a .
$$

见 [`opposite`](Lean/FourteenGateMarkResult.lean#L76) 与 [`any_path`](Lean/FourteenGateMarkResult.lean#L85)。这里有两把尺。随时间传过去的标签沿路保持。走满十步，若再按起始层的固定分类重新计量，结果恰好取反。再走十步，这一位复原，其他信息仍可能改变。

## 在空间切片里看

把同层实现当作点。只要同入端或同出端就连一条边。任意多次沿边走，标签都保持不动。两种标签都出现，因此每层这张图都不连通。见 [`swap`](Lean/FourteenGateMarkChain.lean#L58)、[`chain`](Lean/FourteenGateMarkChain.lean#L71) 与 [`split`](Lean/FourteenGateMarkChain.lean#L83)。这里的图是实现之间的关系图，跟原来那张平面图要分清。

这是一个有条件的限制。若被选中的入端只含一份实现且总共两份，它也适用。若根本没有入端占满半组，仍有[联合容量不等式](joined-gates.md)，但这套推理不再强迫标签存在。即便标签存在，允许的路径也完全可能来回换半。我们尚缺一个迫使两个标签相遇的平面理由。一般四色证明仍未完成。

[声明索引](checks/proofs.tsv) · [公理依赖](checks/axioms.tsv) · [验证方法](README.md)
