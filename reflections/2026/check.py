"""星汉计划 · 2026 年末思考。用 Python 3.10+ 复算文中有限例子。"""

from itertools import combinations, product
from math import atan2, hypot, isclose, pi, sqrt


def check(condition, error):
    if not condition:
        raise SystemExit("核验失败：" + error)


def colors():
    # A 围住 B、C、D，B 在上，C、D 在下。只接触一点不计相邻。
    for contact, expected in [("共边", 4), ("只接触一点", 3)]:
        edges = list(combinations(range(4), 2))
        if contact == "只接触一点":
            edges.remove((1, 3))  # B、D
        minimum = min(
            len(set(code)) for code in product(range(4), repeat=4)
            if all(code[i] != code[j] for i, j in edges)
        )
        check(minimum == expected, f"B、D {contact}时应需 {expected} 色，得到 {minimum} 色")
        print(f"四区地图：B、D {contact}，最少 {minimum} 色。")


def annulus():
    # 第二册第 10 节。顶点 0..3 在外圈，4..7 在内圈。^ 表示两位异或。
    for state, flip in product(range(4), (1, 2, 3)):
        changed = state ^ flip
        check(changed != state and (changed ^ flip) == state, "连续两次同样的翻转未复原")
    print("两位正负号：4 个状态分别接受 3 种非零翻转，重复相同操作均复原。")
    passed = 0
    for ring in product((1, 2), repeat=4):
        edges = {}
        for i, h in enumerate(ring):
            j = (i + 1) % 4
            edges[i, j] = edges[i + 4, j + 4] = h
            edges[i, i + 4] = 3
            edges[i, j + 4] = h ^ 3
        for i in range(4):
            j = (i + 1) % 4
            for mid in (j, i + 4):
                total = edges[i, mid] ^ edges[mid, j + 4] ^ edges[i, j + 4]
                check(total == 0, f"环带 {ring} 第 {i} 段三角形边差不闭合")

        # 固定首色为 0，沿外圈前三边和四根辐条恢复候选颜色，再检查全部边。
        code = [0]
        for h in ring[:3]:
            code.append(code[-1] ^ h)
        code += [v ^ 3 for v in code]
        passed += all((code[i] ^ code[j]) == h for (i, j), h in edges.items())
    check(passed == 8, f"环带应有 8 组可还原，得到 {passed} 组")
    print("环带：16 组均通过八项局部检查，8 组能还原为全局一致的颜色。")


def rectangle(z, a):
    # 均匀带电薄片的中心法线上，场强以无限平面场强为单位。半长 a，半宽 1。
    return 2 / pi * atan2(a, z * hypot(a, 1, z))


def fields():
    start = rectangle(1, 10)
    radius = sqrt((1 - start) ** -2 - 1)

    def disk(z):
        return 1 - z / hypot(z, radius)

    check(isclose(start, disk(1), abs_tol=1e-14, rel_tol=0), "两片在距离 1 处场强不等")
    print(f"同面密度薄片：圆盘半径 {radius:.8f}，距离 1 处归一化场强均为 {start:.8f}。")
    ratios = [
        ("长方形 10∶1", rectangle(2, 10) / start, 0.581668),
        ("圆盘", disk(2) / disk(1), 0.485781),
    ]
    for name, ratio, expected in ratios:
        check(abs(ratio - expected) < 5e-7, f"{name} 的场强保留比例异常：{ratio}")
        print(f"距离从 1 增至 2，{name}，场强剩余 {ratio:.2%}。")
    for z, expected in [(0.01, 1), (5, 0.5), (1000, 0.25)]:
        ratio = rectangle(2 * z, 100) / rectangle(z, 100)
        check(abs(ratio - expected) < 0.01, f"长方形 100∶1 在距离 {z} 的加倍场强比异常")
        print(f"长方形 100∶1：距离从 {z} 增至 {2*z}，场强剩余 {ratio:.2%}。")


if __name__ == "__main__":
    colors()
    annulus()
    fields()
    print("复算通过。结论限于上述有限枚举和静电模型，不能代替一般证明或物理实验。")
