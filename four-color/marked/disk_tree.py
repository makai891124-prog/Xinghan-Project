"""Small MIT extract from the author's timing51 experiment.

Repository makai891124-prog/das-self-evolving-orchestrator
Commit fb5eed64090d967c38e7458177a7229c39c68e15
File proofloop/timing51/learn.py, lines 27-48 and 62-114.
See disk-tree-MIT.txt for the original license. No previously fitted tree is used.
The calling experiment supplies the dimensions and feature matrix. No council
columns or model-generated features are included. All algorithms use integers
small enough for the matrix products in the original routine.
"""
import numpy as np

A = N = 4


def signals():
    return ()


def decision(t, x):
    while isinstance(t, list):
        k, threshold, left, right = t
        t = left if x[k] <= threshold else right
    return t


def pick(model, row):
    i = decision(model["early"], row["root"])
    return i * N + decision(model["late"][i], row["late"][i])


def gain(values):
    return np.sign(values[:, :1] - values)


def centered(values):
    return 4 * values - np.repeat(
        values.reshape(-1, 4, values.shape[1]).sum(axis=1), 4, axis=0
    )


def tree(X, M, depth, features):
    # Every node can decline the split. All dot products are small integers.
    def grow(ix, d):
        sums = M[ix].sum(axis=0)
        best = int(sums.argmax())
        if not d or len(ix) < 48:
            return best
        current = sums[best]
        split = None
        for k in features:
            x = X[ix, k]
            ts = np.unique(x)
            if len(ts) > 12:
                ts = np.unique(np.quantile(x, np.arange(1, 10) / 10, method="lower"))
            gate = x[:, None] <= ts
            n = gate.sum(axis=0)
            left = gate.T.astype(float) @ M[ix].astype(float)
            rank = left.max(1) + (sums - left).max(1)
            rank[np.minimum(n, len(ix) - n) < 20] = -1e10
            j = int(rank.argmax())
            if rank[j] > current:
                current = rank[j]
                split = k, int(ts[j]), gate[:, j]
        if split is None:
            return best
        k, t, mask = split
        a = grow(ix[mask], d - 1)
        z = grow(ix[~mask], d - 1)
        return a if a == z else [k, t, a, z]

    return grow(np.arange(len(X)), depth)


def fit(data, depth, credit, late_info=True, council=True):
    X, L, Y, D = data
    q = gain(Y)
    # Mix gain with its within-prior residual. Theory-neutral controls below.
    utility = 4 * q + credit * centered(q)
    fe = [j for j in range(X.shape[1]) if council or j < 39]
    fl = [j for j in range(L.shape[2]) if council or not 45 <= j < 45 + len(signals())]
    options = []
    values = []
    for i in range(A):
        x = L[:, i]
        t = tree(x, utility[:, i * N : (i + 1) * N], depth if late_info else 0, fl)
        options.append(t)
        j = [i * N + decision(t, row) for row in x]
        values.append(q[np.arange(len(X)), j])
    V = np.array(values).T
    early = tree(X, 4 * V + credit * centered(V), depth, fe)
    return dict(early=early, late=options)
