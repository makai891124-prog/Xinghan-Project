# 方向何时生成圆

观测与构造第四份研究报告。问题与原始思路由马凯提出，OpenAI Codex 负责重建、对抗推演与核验。日期为 2026 年 12 月 18 日。

## 阅读顺序

- 先打开 pdf/方向何时生成圆.pdf。书签可定位各节，第二页是按问题排列的导读。
- 第 02 节是固定整数主定理。第 03 至 05 节给出一次复用的两个相位与反例。第 06 至 13 节给出证明，第 14 至 16 节审查换轴假设。
- 第 17 至 18 节证明复用次数与权重逐代改变的判据。第 19 节给出整数实验，第 20 节比较张量价格。第 21 节讨论换轴位移也可复用的情形。
- 第 22 至 24 节给出对抗检查、形式化范围和资料。变次数、变权重和两类份数推广是纸面证明。形式化部分覆盖固定整数主极限与例外，未把论文中的一般张量定理作为本工程的结果。

## 在本机重建 Lean

将压缩包解压到路径较短的可写目录。环境需要 Git、Python 3.10 或以上版本和 Lean 版本管理器 elan。进入解压目录，执行下面的命令。Windows 如果控制台的中文编码有问题，可把 python 改为 python -X utf8。

    cd Lean
    lake exe cache get
    python verify.py

Lean 版本锁定为 4.36.0，Mathlib 为 v4.36.0，精确提交和传递依赖见 lake-manifest.json。首次拉取依赖与缓存需联网且需预留足够磁盘空间。没有打包外部库、.lake 编译缓存或机器路径。已有缓存时，核查命令同样有效。在不同系统上，Lean 可能提示 Mathlib 建议采用 module 模式，本工程以标准导入方式编译。

verify.py 先排查未闭合证明和自定义公理，再核对证明索引、执行 lake build 并运行 Audit.lean。预期输出的最后一行为 PASS，检查 135 项公开定理及辅助引理。source/axioms.txt 是实际审计输出。source/proofs.tsv 是模块、行号和声明全名索引。私有辅助证明随相应模块编译，未另计入 135 项。可用以下命令单独查看公理依赖。

    lake env lean Audit.lean

关键入口为 Fourth.calibration。它把任意测度空间上的二元回答族带到整数递推和最终半周长，要求两两切分可积、两点平移不变、一条射线上的每步费用趋于严格正数。Fourth.Admissible.hull_two_limits 给出 m = 1 的偶、奇两相。Fourth.zero_lists 给出 m = 0 的原价。Fourth.Distinct.integer_limit 给出按不同变换收费的版本。其余映射见报告第 23 节。

## 数值与插图

回到含有本文件的根目录，执行下列命令，不需要额外的 Python 包。

    python source/experiments.py

脚本会重新计算并比对全部表格数据和图形坐标。使用 --write 会重写 source/values.tsv 和 LaTeX/values.tex。数据文件保存精确分数。图形坐标经过舍入，受到平台三角函数舍入的微小影响。脚本在 m = 0 时将普通互换比较列记为横线。

## 复编报告

从根目录运行下列命令，或直接打开 LaTeX 文件夹并选择 main.tex。

    tectonic LaTeX/main.tex --outdir pdf

也可以在 LaTeX 目录用 XeLaTeX 对 main.tex 编译两遍。正文使用 xeCJK，在本机以宋体与微软雅黑生成，并为无这些字体的环境设置了 Fandol 回退。建议先安装相应字体或 TeX 组件。不同系统换行与页码可能略有变化，随附 PDF 为核验版。图由 TikZ 与数据生成，不引用外部图片。
