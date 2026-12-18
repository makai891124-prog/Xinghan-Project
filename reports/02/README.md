# 辨别的代价

本项目是《方向、复用与尺度》第 18 节的续篇，可单独阅读和编译。原问题由马凯提出。第二份报告对二元题库、计价规则和可操作范围作了具体选择，结论以各节假设为限。

## 从哪里开始

- `pdf/辨别的代价.pdf` 是 27 页的中文报告，含封面与 26 节。可使用书签，或点第 01 节的节次跳转。先看第 10、14、22 节的三个例子，再看第 16 节的偶数阶结论和第 24 节的动态可替换性。
- `LaTeX/main.tex` 是排版入口，其余 tex 文件和图形代码在同一目录内。图由 TikZ 绘制。可在此目录运行 `tectonic main.tex`，或在具备 xeCJK、TikZ、fontspec、fix-cm 等包的环境中运行两遍 `xelatex main.tex`。本机使用 Windows 宋体与微软雅黑，缺少宋体时模板选用 Fandol 字体。其他字体可能改变分页。
- `Lean/Study.lean` 导入全部主要证明模块，另含三价结点、欧拉计数和边界权重例子。`source/proofs.tsv` 给出文件、行号、声明全名。按报告第 26 节的模块表即可定位。`source/axioms.txt` 是逐条公理依赖记录，`source/references.md` 解释外部资料的使用边界。
- `source/examples.py` 是额外的独立验算。运行 `python source/examples.py` 可看环带判别、两套矩形收费表、探针绕行量和 2、4、6、8 阶极值例。调用 `cheapest(left,right,cost)` 可穷举自备的两张同样大小的二值表，列号从 0 开始，费用函数需在删列后不增加。穷举量随列数指数增长。

## 重新核验

使用 Lean 4.36.0 和 Lake，仅依赖 Std。若使用 elan，版本由 lean-toolchain 指定。首次安装编译器可能需要联网。核验脚本仅需 Python 3 标准库。解压后进入 Lean 目录运行以下命令。

```text
python -X utf8 verify.py
```

脚本检查版本、声明位置、审计列表与实际输出，再以 Lake 构建并逐一检查 131 条定理及辅助引理。也可以直接运行以下两条命令。

```text
lake build
lake env lean Audit.lean
```

证明未使用 sorry、admit、自定义公理或 native_decide。允许 Lean 标准逻辑中的 propext、Classical.choice、Quot.sound。若主动修改源码、引理顺序或行号，可用 `python -X utf8 verify.py --generate` 重建索引和公理记录。复核原包时不需要这个选项。

## 审查分工与限制

三组独立分析分别检查了四色编码与环带、切分标定与四点歧义、物理迁移与同融合异编织的反例。合并后再逐组核查相应正文。审查结果与反方意见写入第 26 节。机器检查针对形式命题，不能代替对模型适用性的判断。

整数权重和无噪声有限任务下的关键推理已核验。平面延拓与积分、连续权重、张量代数连接、物理读数和实验可行性等见正文纸笔推导或外部文献。未在此工程中重证四色定理、一般算术张量几何或量子理论。
