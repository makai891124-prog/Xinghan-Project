# 怎样核验 gln 的横切与竖切

[回到实验](../README.md) · [原始模块](https://github.com/makai891124-prog/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/Foundations/DiagonalArgument/Splitting/CrossingRouterGadget/RowCut.lean) · [星汉的独立提取](../../gln_observation_toolkit/GlnObservationToolkit.lean) · [本次应用](../SeamSquare.lean)

## 先分清三件事

1. [全仓导入图](gln-report.json)记录的是源码结构。在马凯的 [gln 分叉](https://github.com/makai891124-prog/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451)中固定一次提交，逐个核对 Git 对象并用 Lean 读取头部。129,503 个文件中有 129,497 个 Lean 文件，共 18,202,147 行。按显式项目内导入，从 `Results.All` 能到 129,496 个，唯一未到达的文件是 `Challenge.lean`。词法扫描命中的 516 处 `sorry` 都在该文件。文件数、导入可达性、声明是否依赖额外公理是三项不同的检查。这里没有全库复编的结论。
2. [源码清单](row-sources.json)和[核验结果](slice-result.json)对应上游的一个小闭包。取 `RowCut` 本身和 50 个项目内前置模块，在上游锁定的 Lean 4.34.1 和 Mathlib 版本逐个编译，并向 Lean 查询 13 条声明的公理依赖。只使用 `propext`、`Classical.choice`、`Quot.sound` 的子集。清单记录每份原文的 SHA-256，没有拷贝第三方证明正文。
3. 星汉的 [GlnObservationToolkit](../../gln_observation_toolkit/README.md) 在 Lean 4.36.0 独立提取了四角网络恒等式。本目录上层的 `SeamSquare` 导入这份提取，给每个外部词保留同一份四角数据，结合局部加法守恒，在另一个切向作有界测试。两个版本独立编译，没有混用二进制模块。

## 重放 51 个文件

Python 3.10+、Git、Elan。上游仓库很大，准备足够磁盘，先检查锁定的源代码和构建文件，再在独立目录运行。下面以 POSIX shell 为例，工作路径可自行换短。已有包含该提交的仓库时可跳过克隆。读取固定 Git 对象不需要检出全库。

```sh
here="$(pwd)"
git clone --bare --filter=blob:none https://github.com/makai891124-prog/gln.git /tmp/gln-source.git
python -B row_slice.py extract /tmp/gln-source.git /tmp/gln-row-check
cd /tmp/gln-row-check
lake exe cache get Mathlib
lake env python -B "$here/row_slice.py" build --jobs 2
```

提取命令要求输出目录尚未存在。若用 PowerShell，先记下 `row_slice.py` 的绝对路径，最后一行传入该路径。构建前核对编译器提交、Lake 清单、每个依赖的 Git 提交以及 51 份源文件。编译按导入层次推进。最后一行会核对本地生成的 JSON 和随附的语义结果。警告与详细输出在工作目录的 `row-logs`。如上游服务器不支持部分克隆，可在完整裸仓库运行同一提取命令。

[constantterm/gln](https://github.com/constantterm/gln) 保留上游署名和 [Apache 2.0 许可](https://github.com/makai891124-prog/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/LICENSE)。这里验证的是有限网络的求和恒等式及其前置依赖。由此不能推出上游其他数学主张成立。

## 在另一套工具中核对 M39

[das-mathpy-universal-toolkit 的固定提交](https://github.com/makai891124-prog/das-mathpy-universal-toolkit/tree/b65b0017274ef5c3ad89be543668510ed07f7b2f) 中，M39 用三阶 Hankel 行列式检测二色树自旋的限制。这里仅复核它的主 Lean 文件及对应 Python 基准，不导入工具库的其他模块。上游为 MIT 许可。

先检查固定的 [Lean 源码](https://github.com/makai891124-prog/das-mathpy-universal-toolkit/blob/b65b0017274ef5c3ad89be543668510ed07f7b2f/lean/M39_ChromaticTreeSpinHankelAndDescentCore.lean) 与 [Python 程序](https://github.com/makai891124-prog/das-mathpy-universal-toolkit/blob/b65b0017274ef5c3ad89be543668510ed07f7b2f/das_math_toolkit/m39_chromatic_tree_spin_hankel_descent.py)。以下命令会从指定的本地仓库读取三个锁定对象，核对摘要，在临时目录运行这两份源码。Python 使用隔离导入，仍应按运行第三方代码的方式评估许可与信任。

```sh
git clone --bare --filter=blob:none https://github.com/makai891124-prog/das-mathpy-universal-toolkit.git /tmp/das-math.git
python -B spin.py /tmp/das-math.git
```

在 Lean 4.36.0 复编，8 个名称以 `_core` 结尾的声明都不依赖任何公理。Python 与固定提交的基准一致。整数域中出现的行列式 4 在特征二中会消失。[星汉的推导](../CLOCK.md) 从四元素域上的字符矩阵开始，得到保留秩所需的两个可逆变换。
