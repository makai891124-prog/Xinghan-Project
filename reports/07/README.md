# 为什么转两次会反向

这是“观测与构造”第七份中文研究报告。正文见 [36 页 PDF](pdf/为什么转两次会反向.pdf)。从第 03 节的一件试件、第 07 节的补偿成本和第 16 节的极限定理开始，能较快看清三个问题的区别。

## 结果和适用范围

- 二元询问、复用以及观测等价本身容许不止一种换轴。报告先明列自由秩二、可加性等模型假设。
- 第 03、04、05、06 节提供四类可检验判据。三次精确余类数的下界限于整数参数的完整绝对指标询问。
- 第 07 节给出复用数至少为三时的极小值及所有等号条件。第 08 节改变代价函数后，选择可能逆转。此原则属于待检验的物理机制。
- 第 16 节把第六份第 26 节的对称马尔可夫模型推广为两个留存概率。主工程形式化了实际路径、傅里叶模式的充分和必要条件、所有合格二元初价的有限点集极限。
- 第 27、28、31 节的加权模式引理和三组三角格例子有 Lean 证明。第 29 至 31 节把这些结果移到一般格并给出完整费用分类的论证属于纸面证明。第 24 节的反演例子也属于纸面证明。

## 文件

- [LaTeX 主文件](LaTeX/main.tex) 引入各章节与图表数据，图形均使用 TikZ。
- [主定理](Lean/MarkovLimit.lean) 中的 `Seventh.symmetric_limit` 是所问的原命题，`Seventh.markov_limit` 是非对称推广。[联合结论](Lean/Seventh.lean) 连接计数识别、单位和点对费用。
- [最坏分支代价](Lean/Minimax.lean) 与 [余类计数](Lean/CountTest.lean) 分别给出极小值、三问上界和任意两问的见证。
- [补篇](source/BalancePoint.lean) 在原始递推上证明了两种吸收临界点的加权模式极限。它是独立编译入口。
- [主索引](source/proofs.tsv) 的行号相对于 Lean 目录。主工程 66 个证明模块、462 项公开定理或引理，含前册沿用的 49 个模块和 361 项。补篇另有 2 项，本册合计新增 103 项。主工程的 Audit.lean 只用来查询公理。
- [主工程公理检查](source/axioms.txt) 和 [补篇检查](source/critical-axioms.txt) 给出核验输出。[参考资料](source/references.md) 列出外部材料和用途。

## 独立复核

解压后，先用匹配的 Lean 4.36.0、Lake、Git 和 Python 3.10 或更高版本。数学库版本由 lake-manifest.json 固定。包中不含外部依赖缓存。首次拉取依赖和可用的预编译缓存需要网络和磁盘空间。

```text
cd Lean
lake exe cache get
python -X utf8 verify.py
lake env lean ../source/BalancePoint.lean
cd ..
python -X utf8 source/experiments.py
tectonic LaTeX/main.tex --outdir pdf
```

主检查器会对主工程做构建、清单和公理检查。补篇应输出两项声明，只依赖 propext、Classical.choice、Quot.sound。数值脚本只使用 Python 标准库，包括枚举矩阵、真实路径求和、临界翻转位置、隐藏时间方向以及绘图数据检查。添加 `--write` 可重写 LaTeX/values.tex。

Tectonic 输出为 pdf/main.pdf。TeX 引擎需要中文字体和宏包，优先选用 Windows 宋体和微软雅黑，另设 Fandol 回退。环境变化可能改变断行。压缩包根目录的 SHA256SUMS.txt 列出其余文件校验值。

## 读下标时易混淆的两点

1. 报告中 n 是符号数量。Lean 的 paths、walk、signal 从零开始计第一次选择之后的转移数，下标相差 1。
2. 报告中无限余类表示不可用。Lean 的 Nat.card 对无限对象返回 0，三问用正数识别，极小值模型的可行两支均满秩。

