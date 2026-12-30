"""Read the six short moves of CROWN.md. No planar graphs or partitions generated."""
ROUTE = {
    "0202021213": {
        "5": "013232",
        "6": "013132",
        "24": "130302",
        "35": "031232",
        "68": "013132",
    },
    "0102010212": {
        "456": "123203",
        "7": "021323",
        "8": "021213",
    },
    "0101021212": {
        "9": "132302",
        "01234": "123030",
        "5": "123203",
    },
    "0101213132": {
        "0123": "123020",
        "4": (8, -1, "1230", "0202021213"),
        "5": "023121",
    },
    "0202121232": {
        "2": "230301",
        "3": (2, -1, "0312", "0101213132"),
        "4": "231301",
        "0125": (0, 1, "3021", "0102010212"),
    },
    "0202023232": {
        "0": (2, 1, "0321", "0202121232"),
        "4": (2, -1, "0321", "0202121232"),
        "56789": (0, 1, "0312", "0101021212"),
    },
}


def arc(word, i, j):
    return "".join(str(v) for v in range(10) if 0 < (v-i) % 10 < (j-i) % 10
                   and (int(word[v]) >> 1) != (int(word[i]) >> 1))


def verify():
    done = set()
    straight = moved = 0
    for word, row in ROUTE.items():
        for tag, value in row.items():
            after = "".join(str(int(t) ^ (str(i) in tag)) for i, t in enumerate(word))
            if isinstance(value, str):
                centre, ring = value[0], value[1:]
                assert len(ring) == 5 and set(value) <= set("0123")
                for j, c in enumerate(ring):
                    assert c not in centre + ring[j-1] + (after + after)[2*j:2*j+3]
                straight += 1
            else:
                offset, step, perm, target = value
                assert sorted(perm) == list("0123") and offset % 2 == 0 and abs(step) == 1
                y = "".join(perm[int(after[(offset + step*j) % 10])] for j in range(10))
                assert target == y and target in done
                moved += 1
            print(word, tag.rjust(5), after, "->", value)
        if len(row) == 3:
            # The pivot is the middle tag except in the last row.
            pivot = "56789" if "56789" in row else list(row)[1]
            other = set(row) - {pivot}
            for i in map(int, pivot):
                for j in range(10):
                    if str(j) not in pivot and int(word[i]) // 2 == int(word[j]) // 2:
                        assert {arc(word, i, j), arc(word, j, i)} & other
        done.add(word)
    a, _, _, _, b, _ = ROUTE
    assert [arc(a, *pair) for pair in [(1, 5), (5, 7), (5, 9)]] == ["24", "6", "68"]
    assert arc(b, 1, 3) == "2" and arc(b, 3, 5) == "4"
    for t in (7, 8, 9):
        assert (arc(b, t, 3), arc(b, 3, t)) == ("02", "46")
    assert "02" + arc(b, 0, 2) + arc(b, 4, 6) == "0215"
    assert (straight, moved) == (15, 6)
    print(len(done), "words,", straight, "direct,", moved, "to earlier words")


if __name__ == "__main__":
    verify()
