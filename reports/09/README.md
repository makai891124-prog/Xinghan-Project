# 记住过去要占多少个单元？

第九份中文研究报告 · 同一组二元单元上的预测、补偿与几何选择

先打开 pdf 目录的 42 页报告。第 07–10 节与第 40–41 节组成一个可以逐拍复核的例子，第 37 节给出六项可直接对照的实验，第 38 节列明形式化边界。

## 只看机器

在解压后的根目录，用 Python 3.10 或更高版本运行以下两条命令。只用标准库，请保持断言启用。

```text
python -X utf8 source/controller.py
python -X utf8 source/experiments.py
```

controller.py 验证交付的四张表，检查所有合法的旧寄存器地址、来符号和目标余类对。J 是方格，H 是三角格。每拍到来前先用旧地址查 read 表。输出的前三位是六态编号，中间一位是猜测，末三位是前一轮的实物号。把状态号、来符号和五位目标号拼成九位地址，查 write 表取得新寄存器。两台机器分别只有 30、34 个工作地址可达。每张表按从零开始的地址顺序每行一项。追加 --write 可重建原表。

experiments.py 枚举六态结构、检验同余代表、比较预告贪心与动态规划，按有理数计算预测及错误分位数，并检查 tex/values.tex。追加 --write 可重建绘图数据。数值检查不会替代极限证明。

## 证明与排版

安装 elan、Lake、Lean 4.36.0、Python 3.10 或更高版本和 Tectonic。建议解压在较短的本地路径下。在根目录执行以下命令。

```text
cd Lean
lake exe cache get
python -X utf8 verify.py
cd ..
tectonic tex/main.tex --outdir pdf
```

外部依赖首次获取需要网络。Mathlib 由 Lean/lake-manifest.json 固定到 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。未打包外部库缓存。Tectonic 生成 pdf/main.pdf。排版优先使用宋体和微软雅黑，缺少宋体时使用 Fandol 备用字体，可能引起换行变化。

Lean/Ninth.lean 为入口。verify.py 执行 lake build 和 Audit.lean，重读索引并检查公理。128 个模块共 818 条列出的公开定理及引理，含此前 590 条和本次新增 228 条。指令 #print axioms 的结果只允许 propext、Classical.choice 和 Quot.sound。既有导入风格会显示模块系统提示。成功结束时会显示以下一行。

```text
PASS: 818 public theorems, including auxiliary lemmas, checked.
```

source/proofs.tsv 给出每项声明的文件和行号，source/axioms.txt 为实测公理清单。请按公开名称检索。若随手修改代码导致行号或索引变化，可在备份自己的副本后使用 verify.py --generate 重建并检查索引。

## 主要入口

| 报告部分 | Lean 声明，省略 Ninth. |
|---|---|
| 可区分与最少状态 | Residual.exact_quotient、Roll.minimum、Library.joint_tests_iff |
| 开环整数硬件 | Library.square_capacities、Library.triangle_capacities、Library.minimum_limit |
| 预告与共同地址 | Preview.narrow_iff、Preview.greedy_step、Preview.packed_iff |
| 因果策略与正容限 | Typical.raw_optimal、Typical.high_witness、Control.cut_limit、Typical.capacity_limit |
| 反馈标定 | Typical.feedback_limit、Typical.feedback_triangle |
| 幂次风险与共同收费 | Risk.moment_limit、Risk.growth_compare、Risk.critical_antitone、Risk.memory_cut |
| 可逆更新与档案 | Risk.tick_inverse、Risk.archive_count、Risk.archive_limit |

报告在第 38 节区分纸面论证与机器证明。特别是第 14 节的接口总预算和附录的具体电路没有被整体翻译成 Lean。存储上界不含时钟、接线及能量，未验证自然界会自发采用哪个目标。外部对照见 source/references.md。SHA256SUMS.txt 对其余归档文件给出 SHA-256。
