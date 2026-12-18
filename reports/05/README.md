# 从一个比特到两个方向

第五份中文研究报告 · 可区分历史的增长与变复用次数极限 · 2026 年 12 月 18 日

## 先读什么

- pdf/从一个比特到两个方向.pdf 共 27 页。第 01 节有可点击的阅读路径，第 25 节有机器核验范围表。
- 第 02 至 08 节把二元询问变成可重复的语境实验。区分了可见维数、两项操作的独立性、生成全部状态、已知处理后恢复净次数这四件事。操作顺序和未标记分支不在恢复保证之内。
- 第 09 至 15 节给出可逐代改变复用次数与左右份额的充要条件，并用真实二元门槛建立必要性。计划在开始时给定，每轮各节点条件份额相同。结论要求对所有合格初价和每个固定有限格点集成立。
- 第 16 至 23 节研究方向记忆、相关历史、角扩散与共享索引价格。第 19 至 20 节给出完整历史为非零高斯整数乘法时的推广。第 24 节记录三个方向的反例检验。

## 复现图表与 PDF

在解压目录下运行。Python 3.10 或以上即可，只用标准库。请保留子目录结构。

~~~text
python -X utf8 source/experiments.py
tectonic LaTeX/main.tex --outdir pdf
~~~

第一条重算并核对封面、曲线、衰减表、任选符号成对抵消的有限枚举和扩散例子。需要重新写入数表时才在命令末尾加 --write。source/clock.tsv 是第 17 节若干轮的数值，source/blocks.tsv 是第 18 节的有限枚举。无限轮的结论另有证明。

第二条写入 pdf/main.pdf。已附的中文文件名 PDF 直接可读。首次使用 Tectonic 可能需要网络下载 TeX 包。原版采用 Windows 宋体与微软雅黑，缺少宋体时使用 Fandol，字体差异可能改变分页。LaTeX/main.tex 为总入口，values.tex 是实验脚本生成的 TikZ 数据与表格行，其余四个文件分别是正文的四部分。文献定位见 source/references.md。

## 核验 Lean 4

安装 Git、elan 和 Python。进入 Lean 子目录，保留 lean-toolchain、lakefile.toml 和 lake-manifest.json。

~~~text
lake exe cache get
python -X utf8 verify.py
~~~

固定 Lean 4.36.0 和 Mathlib v4.36.0，后者的 Git 提交为 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。首次运行要联网获取依赖与缓存，压缩包省略了 .lake。若只想检查已完成的构建，可以在 Lean 内运行 lake env lean Audit.lean。

verify.py 核对公开声明行号、占位证明扫描、工具链版本和 lake build 的退出码，随后调用 Lean 输出每条声明的公理依赖。成功时最后一行应含 PASS 和 260。允许的依赖只有 propext、Classical.choice、Quot.sound。source/proofs.tsv 记录文件名、行号、声明名。source/axioms.txt 保存本次核验版本与完整输出。260 项包含辅助引理，本册 Fifth 命名空间 125 项，从前册沿用 135 项。并非 260 条独立的新研究结果。

## 证明入口

|文件|主要声明（省略 Fifth 前缀）|报告|
|---|---|---|
|Words.lean、WordRank.lean|Words.representation、Words.count_criterion|02 至 04|
|Rank.lean、QuotientGrowth.lean|growth_rank_two、observable_criterion|04|
|Origin.lean|Origin.finite_imitation、Origin.rich_iff、Origin.observable_cross|05 至 07|
|Schedule.lean、Spectral.lean|Plan、Diverges、spectral、converse|09 至 11|
|Angular.lean、Bridge.lean、Sufficiency.lean|angular_uniform、suffices_all|12 至 13|
|Tax.lean、Obstruction.lean、Necessity.lean|witness_ok、obstruction、necessary|14|
|Criterion.lean|variable_limit、criterion、fourth_mode、single_pair_family、fixed_pair_fails|09 至 14|
|Synthesis.lean|axis_schedule、synthesis|15|
|Correlated.lean|Correlated.counterexample|18|
|Diffusion.lean|diffusion、fair_amplitude、fair_probe_uniform|21|

总入口为 Fifth.lean，Audit.lean 只是公理检查。正文轮次从 1 起，代码从 0 起。代码以列表承载有限点集，切分和凸包价格允许重复输入。

第 08 节决策树、第 16 至 17 节定量推论、第 19 至 20 节定理七、物理实验解释和张量对接按纸面推导阅读。第 21 节的模态极限已核验，未声称证明随机过程路径空间的弱收敛。没有采集实际粒子实验数据。

## 文件校验

压缩包内 SHA256SUMS.txt 列出交付文件相对路径及 SHA-256。已在单独的空构建目录用相同的外部 Mathlib 依赖重新编译 36 个模块，再运行公理检查。交付包中的 Lean 文件已与该次输入逐字节比对。

