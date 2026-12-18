# 星汉计划

**观测与构造 · 马凯的研究档案**  
Xinghan Project · Observation and Construction

如果没有预先给定长度，只知道两个方向、单元可以复用，以及哪些差别暂时观察不到，能从这些条件中确定什么？为什么接上一段未来，原本看起来相同的两个过程又能被区分？九册报告从这些问题出发，逐步研究计数、记忆、时间相关性与几何标定。

[读第一册](reports/01/pdf/方向、复用与尺度.pdf) · [读最新一册](reports/09/pdf/记住过去要占多少个单元.pdf) · [原始文稿](originals/) · [全套下载](https://github.com/makai891124-prog/Xinghan-Project/releases/tag/v1.0.0) · [许可证与署名](LICENSE-DOCS.md)

## 九册报告

九册共 279 页。点击标题打开 PDF。各册保留当时的 LaTeX 源文件、Lean 4 工程、证明索引和复核材料，能够独立阅读。

| 册 | 中文报告 | 页数 | 主要问题 | 资料 |
|---|---|---:|---|---|
| 01 | [方向、复用与尺度](reports/01/pdf/方向、复用与尺度.pdf) | 23 | 从人类提问到观测等价、加乘、联合恢复与算术张量几何对照 | [源码与复核](reports/01/) |
| 02 | [辨别的代价](reports/02/pdf/辨别的代价.pdf) | 27 | 最小观测代价、平面着色和接续实验 | [源码与复核](reports/02/) |
| 03 | [历史怎样给出尺度](reports/03/pdf/历史怎样给出尺度.pdf) | 27 | 偶数阶差异、共同测地条件与历史拼接 | [源码与复核](reports/03/) |
| 04 | [方向何时生成圆](reports/04/pdf/方向何时生成圆.pdf) | 25 | 换轴规则、任意固定复用次数与方向平均 | [源码与复核](reports/04/) |
| 05 | [从一个比特到两个方向](reports/05/pdf/从一个比特到两个方向.pdf) | 27 | 无碰撞可追溯性、换基反例与变复用次数 | [源码与复核](reports/05/) |
| 06 | [时间怎样选出一把尺](reports/06/pdf/时间怎样选出一把尺.pdf) | 30 | 时间相关性、生成元识别与任意相关历史 | [源码与复核](reports/06/) |
| 07 | [为什么转两次会反向](reports/07/pdf/为什么转两次会反向.pdf) | 36 | 换轴平方、最小补偿与马尔可夫标定 | [源码与复核](reports/07/) |
| 08 | [先知道哪一支，会改变几何吗](reports/08/pdf/先知道哪一支，会改变几何吗.pdf) | 42 | 多步补偿、预告次序与一般格的极限 | [源码与复核](reports/08/) |
| 09 | [记住过去要占多少个单元](reports/09/pdf/记住过去要占多少个单元.pdf) | 42 | 记忆与预测的联合编码、反馈标定与可逆档案 | [源码与复核](reports/09/) |

## 三条阅读路线

- **从原始问题读起**。先看[五份早期文稿](originals/)与[28 条提问转录](reports/01/source/prompts.tsv)。再读第一册第 03 至 12 节，比较提问、早期回答和后来采用的数学模型。
- **从一个可运行的例子读起**。第九册第 07 至 10 节解释为什么持续预测要记住六类过去。第 40 至 41 节给出方格与三角格控制器。用[同一份程序](reports/09/source/controller.py)可以检查两台机器的所有合法跳转。
- **从证明读起**。第八册的 [LatticeLimit.lean](reports/08/Lean/LatticeLimit.lean) 给出一般格的费用极限条件。第九册的 [TypicalGeometry.lean](reports/09/Lean/TypicalGeometry.lean) 重新检查引入预测反馈后的标定，[RiskArchiveLimit.lean](reports/09/Lean/RiskArchiveLimit.lean) 则研究完整回放历史时的存储代价。

## 怎样复核

从仓库根目录执行。前两项仅需 Python 3.10 或更高版本，使用标准库。

```sh
python -X utf8 verify.py
python -X utf8 verify.py --examples
```

第一项检查发布文件、原稿和各册校验清单，第二项还会逐个运行有限实验与控制器。Lean 证明由各册自己的核验程序检查。以第九册为例，需先准备 Git、elan、Lean 4.36.0 和 Lake。

```sh
cd reports/09/Lean
lake exe cache get
python -X utf8 verify.py
```

第九册工程有 128 个证明模块，[818 条公开定理和引理](reports/09/source/proofs.tsv)包含继承的声明，其中 228 条为该册新增。[公理依赖记录](reports/09/source/axioms.txt)随源码提供。各册工程有重叠，跨册数字不可直接相加。首次取得依赖需要联网。排版与其他构建方式见各册 README。

## 研究边界与引用

马凯提出问题和早期思路。原稿含与 DeepSeek 等工具的讨论，后续九册由马凯提出研究方向，OpenAI Codex 协助分析、对抗推演、编程和核验。报告分别标示原始主张、重建模型、纸面论证、有限实验和已形式化结论。Lean 核验覆盖明确写出的命题和假设。几何比较依赖所选操作、允许的观测与收费方式，物理解释有待实验检验。

引用时请给出“马凯，星汉计划，册号及标题，节号，v1.0.0”以及对应链接。可下载 [CITATION.cff](CITATION.cff) 与 [机器可读目录](catalog.json)。欢迎通过 [Issues](https://github.com/makai891124-prog/Xinghan-Project/issues) 提交反例、复核结果或勘误，注明册号、节号或 Lean 声明名。

原创软件采用 [MIT](LICENSE)，原创报告和图表采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/deed.zh-hans)。历史档案及第三方材料的范围见[许可说明](LICENSE-DOCS.md)。
