# 先知道哪一支，会改变几何吗？

第八份研究报告 · 最小补偿原则的由来与一般格的费用极限

先读 pdf 目录中的中文报告。PDF 有 42 页，书签通向 41 节和封面。第 10 节可以手算封面的四个数字，第 37 节把不同实验放在同一张表上，第 28 节给出一般格费用极限的精确条件。

## 从哪里检查证明

- Lean/LatticeLimit.lean 中的 Eighth.lattice_limit 是主定理。Eighth.history_iff 处理一般相关历史，Eighth.path_modes 接上两态马尔可夫过程。Lean/TriLimit.lean 的 Eighth.Tri.triangle_limit 给出三角格实例。
- Eighth.shared_library、Eighth.early_code、Eighth.early_ranking 处理公共库存和提前编码。Eighth.Choice.endpoint_choice 处理任意固定步数（至少两步）的对称留存链。
- source/proofs.tsv 列出文件、行号和全限定名。source/axioms.txt 是对应的逐项公理记录。Lean/Audit.lean 载有检查指令。89 个证明模块包含本册所依赖的前册源码，590 条公开定理和引理中有 126 条为本册新增。
- 第 16–26 节的预测、预告分组、正失败容限和风险增长率保留为纸面论证。数值程序只检验例子。第 38 节列出实验设计，尚无本模型的物理验证。

## 解压后复现

需要安装 elan、Lean 4.36.0、Lake、Python 3.10 或更高版本及 Tectonic。首次准备依赖需要网络。Mathlib 由 Lean/lake-manifest.json 锁定到 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。外部库和构建缓存不随包分发。可在较短的本地路径解压，然后从含本文件的目录执行以下命令。

```text
cd Lean
lake exe cache get
python -X utf8 verify.py
cd ..
python -X utf8 source/experiments.py
tectonic LaTeX/main.tex --outdir pdf
```

verify.py 构建工程，核对声明索引，对每条公开定理及引理执行 #print axioms。公理仅允许 propext、Classical.choice、Quot.sound。部分旧模块的导入方式会出现提示。预期末行如下。

```text
PASS: 590 public theorems, including auxiliary lemmas, checked.
```

experiments.py 只用 Python 标准库。默认核对 LaTeX/values.tex，追加 --write 可重写图表数据。不要用 Python 的 -O 选项跳过断言。Tectonic 生成 pdf/main.pdf。排印使用宋体和微软雅黑，缺少宋体时使用 Fandol，字体差异可能改变分页。

SHA256SUMS.txt 按相对路径记录压缩包内其余文件的 SHA-256。source/references.md 记录参考材料与适用范围。
