# 时间怎样选出一把尺

第六份中文研究报告 · 生成元的可识别性与任意相关历史的极限 · 2026 年 12 月 18 日

## 阅读入口

- pdf/时间怎样选出一把尺.pdf 共 30 页。第 01 节有阅读路径，左侧书签可逐节跳转。
- 第 02 至 08 节回答静态观测、等变选择、响应判据和单位恢复。仅保留“哪些记录彼此等价”可能丢失选轴信息。已选出 J 时，将状态 x 与 Jx 生成的子格指数化为平方长度。
- 第 09 至 15 节给出倒放、滞后和一位记忆的对抗例子，以及跨实验一致性和有噪声时的确定性唯一界。
- 第 16 至 23 节完成第五份第 19 至 20 节定理七的双向证明，并对非零整数格乘子删去独立的尺度假设。任意相关指各批完整历史的联合权重可任意给出，每批有限、非负、归一且不依赖样本，各路径由同一非零高斯整数作用于一份样本所有点。
- 第 24 至 29 节含罕见长路径、两支输出恢复、二态链、物理解释与复核索引。纯组合结论尚未把某个真实物理系统唯一对应到本模型。

## 复算和排版

在解压根目录下运行。Python 3.10 或以上，只用标准库，无需安装 Python 扩展。

~~~text
python -X utf8 source/experiments.py
tectonic LaTeX/main.tex --outdir pdf
~~~

首条命令核验随附的数表和图表数据，若需覆盖重建这些数据再使用 --write。第二条命令生成 pdf/main.pdf。附带的中文文件名 PDF 可直接阅读。LaTeX/main.tex 使用 XeTeX、xeCJK 和 TikZ。首次使用 Tectonic 可能需要网络下载宏包。原排版采用 Windows 宋体和微软雅黑，找不到宋体时改用 Fandol。不同字体或版本可能产生不同分页。

|数据文件|内容|
|---|---|
|source/cycles.tsv|封面和第 04 节的 72 个转移计数，每行分母为 12|
|source/reverse.tsv|第 10 节的正放与倒放概率，用分数保存|
|source/memory.tsv|第 13 节的 1728 项转移、相邻联合概率与前一步比特|
|source/paths.tsv|第 24 节的伸长、原始及加权谐波、纵横价比|
|LaTeX/values.tex|第 24 节表格的自动生成部分|
|source/references.md|背景资料、原始位置及适用范围|

第 12 节的 512 个三元组合由脚本直接枚举核对。除第 24 节的舍入方向和浮点价格外，有限转移表使用整数或有理数运算。数表与图均为模型实验，没有真实设备数据。

## 验证 Lean 4

需要 Git、elan 和 Python。进入 Lean 子目录，保持所有相对路径不变，依次执行

~~~text
lake exe cache get
python -X utf8 verify.py
~~~

工具链为 Lean 4.36.0，Mathlib v4.36.0 由提交 fc4f59e577feb1a4956671bc04ac18aaaf8cd842 固定。外部依赖和 .lake 缓存未打包，首次安装需联网。若已完成 lake build，可以运行 lake env lean Audit.lean 查看逐项公理依赖。部分前册文件会出现推荐迁移至 module 的提示。

verify.py 比对公开证明的声明名、行号与 Audit.lean，扫描占位证明，然后执行 lake build 和公理检查。PASS 行应给出 361 个公开定理与引理，包含本册新增的 101 项及前册的 260 项。source/proofs.tsv 是逐行索引，source/axioms.txt 为本机的验证输出。公理依赖限于 propext、Classical.choice、Quot.sound。没有另加公理。

### 形式化阅读顺序

下表省略命名空间 Sixth。研究极限可以从 HistoryLimit.lean 第 45 行及第 52 行逆向阅读。

|文件|核验内容|
|---|---|
|History.lean|Batch、EvenDies、Universal、Pairs 和 Calibrates|
|EvenMix.lean|even_uniform，偶频率推出关于起始方向一致的平均极限|
|HistorySuff.lean|affine_error、Batch.batch_error、history_suffices，涵盖短路径与凸包提升|
|HistoryGate.lean|gate_ok、gate_growth、gate_circle，实际二元仪器及两点反推|
|ProbeFourier.lean、Moments.lean|probe_fourier_ne、recover_moment，证明所有非零偶频率可检测|
|Escape.lean|inverse_bound、scale_of_even，由整数格的离散性推出平均伸长趋于无穷|
|HistoryLimit.lean|history_limit、history_exact、history_closure、single_meter、failed_pair|
|Response.lean|Response.primitive_iff、response_conj、lag_trichotomy，整数响应、换基与幂|
|UnitFrame.lean、FrameCovariant.lean|Frame.intrinsic_cross、parallelogram、axes_identify、same_index_iff|
|Intrinsic.lean、Sixth.lean|Frame.no_static、intrinsic_limit、response_to_calibration|

机器证明从已给出的可见整数群、响应算子或路径批次开始。第 03 节静态分类、第 08 节的单调性夹逼、各个物理实验的概率模型、反例、噪声界和第 26 节的马尔可夫推论保留为纸面论证。第 28 节列出详细边界。

### 交付检查

已在单独解压目录使用空的项目对象目录及相同外部工具链、Mathlib 依赖重编 49 个模块，并重新执行公理检查。交付包中全部 Lean 文件逐字节比对过该次输入。SHA256SUMS.txt 记录文件内容校验值。
