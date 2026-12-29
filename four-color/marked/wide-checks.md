# 能决定什么，怎样核对？

[实验 18](wide.html) · [算例](wide.md) · [证明](wide-proof.md) · [逐项记录](checks/wide-proof.json)

## 先分清三种答案

|结果|含义|
|---|---|
|`one`|给出一组逐盘点数，目标系数为一|
|`no`|只在指定的约束下排除。若点表已指定，只判断这份点表|
|`outside`|目前的条件不够，仍可能有解|

[wide.py](wide.py) 中 `peel` 接受指定的空盘集合，`inspect` 接受一串可核对的操作，`last` 接受一张指定的最终空盘和一份行表。`complete` 回答给定窄步前缀后是否可以再空零张或一张。`offer` 自己寻找一份点表，不能证明不存在。程序把第 $i$ 位为一的非负整数读成包含第 $i$ 个盘的行，整数按位异或表示行相加。行表用序列存储，不能去重。

## 第 181 张图

[训练对照](disk-results.md)的两次失手来自同一张图。固定相同的前十三步，另外只许留空一张。程序分别生成 8 份 Lean 输入，内核逐一检查。

* 6、11、14 号可用。每份检查真实的端口表、点数、总次数、消元、读数、目标系数以及存在合法三边着色。
* 7、10 号的七行余表秩都是六。排除该空盘集合下全部正点分配。
* 12、17、19 号没有碰到所用相关组。由正点行相关直接排除。

初步检查时，通用等式编译通过，旧的合并排序不能被证明项中的 `decide` 直接化简。改用逐项插入并独立证明行内次序不影响结果。判断带函数的嵌套选项是否返回失败时采用定义化简。最终 8 份均不依靠外部计算作为证明公理。网页用独立的整数计数核对奇偶，七行简表中的 5 份各检查所有 128 个目标，给出开关组合或相互矛盾的行。页面和实测路径只是展示，证明入口在下表。

## 回看老题

同一批已有解的 76 张网，各固定原来的[拆法](certificates.py)。找到新方案时不输入原点表。下文的比较已知这些网有解，不能用来估计对未来图的成功概率。多次尝试后的合并数和一条路径的首试数分开记。

|问题|通过|补充|
|---|---:|---|
|旧的单一路径 `pivot.propose`|64/76|只用碰到两行或三行的空盘|
|新的单一路径 `wide.offer`|67/76|优先顺序也有改动。丢失两份旧的成功，另有五份独得|
|旧路径没走通的 12 份，保留每一步继续|5/12|累计 69 份。仍有 7 份未沿原路通过|
|同时保留旧路、继续走和另从开头选|70/76|又增一份。合并多个机会，不能当作一条规则的分数|
|把原点表交给旧规则读取|44/76|只检验已知的那一份表|
|把原点表交给新规则读取|55/76|余下 21 份都报超出范围，原表仍有原来的证书|

本次新增 6 份老题的点表核验。48、60、126、140、192 个顶点的五张从原停点补上。140 个顶点的那张连续处理了两张各碰五行的空盘。100 个顶点的那张改从开头选择，走的全是窄步。以上 6 份加前面的 8 份共 14 份。没有改变任何[事前计划](disk-plan.md)、冻结树或留出成绩。

## 程序的独立比对

[check_wide.py](check_wide.py) 用 `foam.truncated` 独立相乘，检验小规模输入。固定种子 489152，变量数 1 到 7。每种 400 份，行数在零与变量数的两倍之间。有意加入相关行、零行和重复行。它们是抽象乘积，未要求来自平面图。共 2,800 份乘积、101,600 个空盘集合、47,184 次指定点表复核、7,050 次带依赖的最后一张盘判别。程序能作结论处均吻合。21,028 个集合报范围外，其中 7,078 个集合在直接展开中有解。逻辑断言在普通模式下运行，未用这些数字充当一般性证明。

## Lean 入口

[主工程](../Lean/Study.lean)中新增 12 个 `FifteenWide` 文件，[声明表](../checks/proofs.tsv)中 69 项。只使用既有的四元素域算术与二元消元。关系的核对可接受任意比较函数，因为只需验证排后行表相同，不依赖排序完备性。具体输入用自然数的大小次序。证书核对中禁用 `sorryAx`、额外公理与警告。

|问题|声明|
|---|---|
|线性式平方与两行缩减|[wide_square](../Lean/FifteenWideSquare.lean) · [eliminate](../Lean/FifteenWideEliminate.lean) · [shorten_local](../Lean/FifteenWideRelation.lean)|
|只剩一张空盘，前面已有窄步|[prefix_value](../Lean/FifteenWidePrefix.lean) · [wide_rank](../Lean/FifteenWideMatch.lean) · [solve_sound](../Lean/FifteenWideCheck.lean)|
|多个空盘交错|[step_exact](../Lean/FifteenWideStep.lean) · [chain_coefficient 与 chain_rank](../Lean/FifteenWideChain.lean)|
|所有点表的双向判别|[Exact.rank、Exact.success](../Lean/FifteenWideExact.lean) · [decide_yes、decide_no、decide_sound、cert](../Lean/FifteenWideRun.lean)|
|完全绕开的相关组|[dependency_zero、forbidden、blocked_no](../Lean/FifteenWideDark.lean)|

在本目录运行，前两行只需 Python 3.10 标准库。第三行需在 [Lean 目录](../Lean/)预先运行 `lake build`。Lean 版本为 4.37.1。

```sh
python -B -X utf8 check_wide.py --full
python -B -X utf8 wide_cert.py
python -B -X utf8 wide_cert.py --lean
```

核对器[在本地生成证明文本](wide_cert.py)，记录里只存输入和指纹。`replay.py --disk` 还会完整重放调度对照，需 NumPy。`--disk --lean` 会另送 1,095 个此前的输入到内核。计算开销与 14 份复查分列。曲面解释的书面范围见[这里](foam.md)。
