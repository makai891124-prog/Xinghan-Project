# 复核说明

以下命令从仓库的 arithmetic 目录运行。所有有限计算都应启用 Python 断言。建议使用 Python 3.10 或更高版本。压缩包或仓库已包含数值证书，复核已有数据无需账户和平台凭证。

~~~sh
python -X utf8 verify.py --manifest
python -m pip install -r requirements.txt
python -X utf8 verify.py --quick
~~~

第一条仅使用标准库，重算清单中的文件摘要，检查已收录的平台模块和公理记录。第二组运行有限实验和证书检查，包括两个大中心上的精确算术、奇偶读出、中心带及部分历史区间。去掉 --quick 可重算耗时更长的旧区间与构造，加 --both 还会重新枚举旧区间。单独的候选搜索可额外使用 SciPy 或 python-flint。带有 --create、--emit 等选项的生成器可能覆盖数据，建议在副本中使用。

## Lean 4

主目录有 459 份 Lean 文件，含 26 个审计入口。26 轮共 2,862 次公理查询，对应 2,862 个不同全名。中心带附录另有两份 Lean 文件和六项审计。声明可能是辅助引理或有条件的归约。查询次数、平台验收题数和无条件数学结果的数量分别统计。

需要 Git、elan、Lean 4.36.0、Lake 和锁定版本的 Mathlib。网络可用时可按以下方式准备环境。若已有匹配依赖，亦可配置 LEAN_PATH 后运行同一核验器。

~~~sh
cd lean
lake update
lake exe cache get
lake env python -X utf8 ../verify.py --quick --lean
~~~

核验器按 [manifest.json](manifest.json) 的依赖顺序在临时目录生成编译产物。最后将 433 个非审计模块一起导入同一个 Lean 环境，逐条比对 2,862 条公理依赖记录。按模块逐一重编可能耗时很长。各轮日志在 [audits](audits/)，顶层 audit.txt 同第 27 轮。来源索引的文件摘要用于识别所收入的版本，不能替代编译和数学审稿。

## 文稿

[排版程序](typesetting/)使用 ReportLab、Matplotlib 与 Pillow。公开版由原脚本重新排版，更新页脚、公开复核说明和平台模块标识，删去提交编号。为保持与研究时的分页一致，程序使用微软雅黑、Consolas 与 Calibri 的常规或粗体字形。字体文件不随仓库分发。默认读取 Windows 字体目录，其他环境可用 XINGHAN_FONTS 指定有授权的字体目录，或修改字体映射。

~~~sh
python -m pip install -r typesetting/requirements.txt
python -X utf8 typesetting/r27doc.py
~~~

各轮技术稿与 PDF 保留写作当时的计数、模型及证据层级。旧稿中的 report.pdf 对应[分轮目录](index.md)的同轮报告。原分轮压缩包中的历史复核命令已汇总到本目录。以本说明中的公开版命令与清单为准。重排 PDF 会改变文件摘要。公开版不含平台回执、账户配置或未验收任务的证明源码。
