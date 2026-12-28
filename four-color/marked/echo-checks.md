# 从实际圆盘到读数，再从读数回到操作

[入门](echo.md) · [证明](echo-proof.md) · [六段实验](echo.html)

## 复算示例

在本目录用 Python 3.10 或更新版运行，标准库即可。没有网络请求。

```sh
python -B -X utf8 echo.py 001101 --flip 3
python -B -X utf8 echo.py 001101 --flip 7
python -B -X utf8 check_echo.py
```

[echo.py](echo.py) 给出四行。每行的 `steps` 列出位置号、两条实际边、已知取反位、收到的原始回答。末两位异或得到算法听到的逻辑回答。位置 0 和补位 $m+1$ 是同一个参照点。选项 `--flip 0` 表示全真，超过实际提问数也不会改动答案。

## 两条计算路线

* **不输入边色的构造。** [span.py](span.py) 从[操作记录](checks/span-input.json)生成线性形式和权多项式，按域函数取系数算出中心表。段的输出通过三个固定接口映回中心。[echo.py](echo.py) 只以这个表和边号回送规则计算某一格或提取三列。恢复过程只接触 `bit(a,b)` 的回答。
* **核对原式。** [check_echo.py](check_echo.py) 先对两半操作的边界做同一个重标记，再逐次缝合真实的盘、缝和四面体点。调用 [raw 和 cleared](check_moments.py) 取得所有相容胞腔赋值，逐颜色对计算闭合面的欧拉数，清除原始多项式分母。以此复算每个无序两点位置，包括两个点放在同一条边上的情形。这里用了有限样本枚举，独立检查分层算法，没有拿枚举充作任意长度的证明。

[保存的结果](checks/echo.json) 含长度 0 到 4 的每个词和两种中心，共 62 份拼接记录、176,964 个无序格。逐格核对之外，每次还检查实际顶点的邻接与循环序、无桥性、简单性、12 份赋值、每项几何缺额、三臂关系、取反符号和两套整体改色后的解码。长度 2,026 的长链另测提问与着色，没有在长链上逐格清分母。

## 听错与对齐

长度 0 到 7 的全部词逐个跑四种协议，对每个无错路径试无错和每个可能的首次错报，共 13,248 局。因为只错一次，第一次出错前路径必定与无错路径相同。预排方案另在长度 0 到 5、错误上限 0、2、3 上，对全零和交替词逐项放错，合计 34,510 局。另查 342 个非零差分。任意词与任意预算的结论以正文的定理范围为准。

[compass.py](compass.py) 对两个连通球面旋转系统求全部对齐。先找一个较少见的三岔口，试所有保留相邻面边数的候选，再试两种整体朝向。一个顶点、一根出边和全局朝向确定后，另外两臂由循环序强制。顺边到另一端，继续做同样的事。检查每处的边和顶点双射是否一致。这个过程既不会认错局部镜像，也不会擅自选择多个对齐中的一个。适用输入是每边恰有两个不同端点的连通球面三价网。

在 0、1、2、3、4、8、41 段上，试乱序顶点、逐点循环移位、改边号以及整体反射。裸中心有 16 个对齐，一段有两个，此后这些样例只剩一个。附表中的第二列记录相邻面边数为 4、5、7 的顶点个数。这个程序只从网的形状求映射，无法判断是哪一对半泡沫。

## 内核检查什么

在 `four-color/Lean` 运行 `python -B -X utf8 verify.py --replay`。下列文件均为主工程 [Study](../Lean/Study.lean) 的实际根或导入项。命名空间是 `Xinghan.Marked.Contact.Span.Echo`。本篇增加 15 个模块、120 条定理和辅助引理。

|所证的步骤|源码|
|---|---|
|任意三臂的门、两种中心、每一格化成一个问题|[Gate](../Lean/FifteenEchoGate.lean) · [Core](../Lean/FifteenEchoCore.lean) · [Port](../Lean/FifteenEchoPort.lean)|
|全部段上顶点的共同加法约束、逐边着色与回读|[Net](../Lean/FifteenEchoNet.lean)|
|自适应计数下界、后缀候选、首次不符、任意长度的上界|[Volume](../Lean/FifteenEchoVolume.lean) · [Suffix](../Lean/FifteenEchoSuffix.lean) · [Confirm](../Lean/FifteenEchoConfirm.lean) · [Chain](../Lean/FifteenEchoChain.lean)|
|预排距离、逐点下界、圈和补线|[Distance](../Lean/FifteenEchoDistance.lean) · [Charge](../Lean/FifteenEchoCharge.lean) · [Cycle](../Lean/FifteenEchoCycle.lean) · [Chords](../Lean/FifteenEchoChords.lean)|
|物理读数的双向转移、两类最优问数|[Protocol](../Lean/FifteenEchoProtocol.lean) · [Unary](../Lean/FifteenEchoUnary.lean)|
|任意复制下的非零等价、亮臂、共同改名、六段例|[Trigger](../Lean/FifteenEchoTrigger.lean)|

这里形式化了具体有限表、连接后的星形列表、域运算、相容读数和任意长度的询问定理。有限数据用到 `decide`。从几何泡沫到该代数输入的拓扑论证、置换的球面实现、任意球面网的存在性、Python 和网页实现均未作为一般定理在 Lean 中验证。Lean 的“预排可辨”以所有不同答卷有足够距离表述，距离与纠错的双向论证见[正文第 5 节](echo-proof.md)。这不是一份四色定理的新证明。
