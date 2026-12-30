"""Compare the embedded reader data to both independent movie checks."""
import json
from itertools import combinations
from pathlib import Path

import twenty
import tenbits
from mesh import check, require


def verify(d, source):
    xy = d.pop("pos")
    require(d == json.loads(json.dumps(source.movie())))
    hole = d["hole"]
    require(len(xy) == len(d["graph"]))

    def orient(a, b, c):
        u, v = xy[a]
        w, x = xy[b]
        y, z = xy[c]
        return (w-u)*(z-v) - (x-v)*(y-u)

    def far(a, b, c):
        u, v = xy[a]
        w, x = xy[b]
        y, z = xy[c]
        q = (w-u)**2 + (x-v)**2
        if 0 < (w-u)*(y-u) + (x-v)*(z-v) < q:
            require(orient(a, b, c)**2 > 30**2 * q)

    active = set(range(len(xy))) - {hole}
    for a, b in combinations(active, 2):
        require(sum((x-y)**2 for x, y in zip(xy[a], xy[b])) > 55**2)
    for a, b in d["edges"]:
        for c in active - {a, b}:
            far(a, b, c)
    for (a, b), (c, e) in combinations(d["edges"], 2):
        if len({a, b, c, e}) == 4:
            require(orient(a, b, c)*orient(a, b, e) > 0 or
                    orient(c, e, a)*orient(c, e, b) > 0)
    signs = [orient(*face) for face in check(d["graph"]) if hole not in face]
    require(min(signs) > 0 or max(signs) < 0)
    print(source.__name__, len(active), "vertices,", len(signs), "oriented triangles")


if __name__ == "__main__":
    src = Path(__file__).with_name("time-atlas.html").read_text(encoding="utf8")
    body = src.split('<script type="application/json" id="data">')[1].split("</script>")[0]
    left, right = json.loads(body)
    verify(left, twenty)
    verify(right, tenbits)
    print("PASS. Both embedded datasets match. The drawings have no crossing edges.")
