# 2026 年末归约与构造附录

**星汉计划 · 伽罗瓦扭转不对称与四比特奇偶菱形**

马凯发起研究方向 · Antigravity（Gemini 3.1 Pro）协助形式化归约、构造搜索、程序实现与核验 · 2026 年 12 月

[回到星汉计划](../../README.md) · [复算两项附录](check.py) · [许可证与署名](../../LICENSE-DOCS.md)

本附录收录 2026 年 12 月围绕两项开放形式化任务完成的**已核验条件归约**与**构造算法框架**。所有内容与星汉计划的既有主线——“换轴参照不对称如何改变局部计费”以及“有限素数观测下的 $\mathbb{F}_2$ 奇偶零空间与投影秩”——直接衔接。

## 两个子附录

| 目录 | 对应问题 | 核心结论 | 状态与边界 | 复核脚本 |
|---|---|---|---|---|
| [bsd_galois_twist/](bsd_galois_twist/README.md) | `bsd` 研究台：`L-bsd-sha-ops-p643-rebuild-theory` | 在 Lean 4.36.0 中完整证明条件归约 `BlockRebuildTheoryFixed → ¬ BlockInitialTheoryFixed`（揭示 `scriptBopIntegralAt` 与 `guardFixed` 的伽罗瓦扭转错位） | 完整 Lean 归约（零 `sorry`，标准三公理 `[propext, Classical.choice, Quot.sound]`）；不构成任一方的无条件证伪或平台裁决 | [check_d4_twist.py](bsd_galois_twist/check_d4_twist.py) |
| [triangle_f2_diamonds/](triangle_f2_diamonds/README.md) | `triangle-log-saving` 研究台：`L-triangle-log-saving-oe01` | 精确刻画 $N = 16814$ 前 166 素数的 $\mathbb{F}_2$ 四维零空间与 16 原子直方图，建立三色对称原子-`0` 菱形分解、Hall 容量二分与 4 比特 König 相变门槛，并给出 `L1` 求解与 Lean 导出管线 | 代数恒等式与 `L1` 层（$K_4$-free、`geom_l1 = 0`、`xor_l1 = 0`）可稳定复现；`L2` 层完整 175 行证书仍开放 | [check_f2_diamonds.py](triangle_f2_diamonds/check_f2_diamonds.py) |

## 快速复核

从仓库根目录运行（仅需 Python 3.10+ 标准库）：

```sh
python -X utf8 reductions/2026/check.py
```

如需复核 C++20 `L1` 求解器自测（需 `g++`）：

```sh
g++ -O3 -std=c++20 -Wall -Wextra -pthread reductions/2026/triangle_f2_diamonds/diamond_l1_solver.cpp -o /tmp/diamond_l1_solver
/tmp/diamond_l1_solver --l1-self-test
rm -f /tmp/diamond_l1_solver
```

`bsd_galois_twist/ImpliesNotInitialFixed.lean` 的 Lean 4.36.0 依赖配置与复编命令见[该目录说明](bsd_galois_twist/README.md#文件与复核)。

## 证据边界与许可

- 本附录**不包含**任何未获验证的完整题目提交、**不包含** `sorry` 占位文件、也**不包含**任何平台私密回执、令牌或上传地址。
- 原创 Lean 证明、Python/C++ 程序与导出脚本按仓库根目录 [MIT License](../../LICENSE) 开源；原创说明文档按 [CC BY 4.0](../../LICENSE-DOCS.md) 开源。
- 涉及的上游命题定义与分块校验模板源自 [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs)（Apache License 2.0），详见各子目录说明与文件头注释。
