"""50-digit mpmath high-precision cross-check of Theorems 6.1(c) and 6.2(b) certificates."""

import json
from pathlib import Path
from mpmath import mp

mp.dps = 50
ROOT = Path(__file__).resolve().parent.parent
DATA = json.loads((ROOT / "data" / "results.json").read_text(encoding="utf-8"))


def check_4a():
    r = DATA["theorem_4a_colon_counterexample"]
    w = [mp.mpf(x) for x in r["w_I"]]
    G = [[mp.mpf(x) for x in v] for v in r["G"]]
    vals = [sum(w[i] * v[i] for i in range(4)) for v in G]
    assert vals == [mp.mpf(9), mp.mpf(11), mp.mpf(10), mp.mpf(9)]
    wc = [mp.mpf(x) for x in r["w_colon_x"]]
    Gc = [[mp.mpf(x) for x in v] for v in r["G_colon_x"]]
    cvals = [sum(wc[i] * v[i] for i in range(4)) for v in Gc]
    assert cvals == [mp.mpf(9)] * 4
    M3 = mp.matrix([
        [Gc[0][0], Gc[0][1], Gc[0][2]],
        [Gc[1][0], Gc[1][1], Gc[1][2]],
        [Gc[3][0], Gc[3][1], Gc[3][2]],
    ])
    d3 = mp.det(M3)
    assert abs(d3 - mp.mpf(6)) < mp.mpf("1e-48")
    for j in range(4):
        assert 2 * Gc[2][j] == Gc[1][j] + Gc[3][j]
    ratio = mp.mpf(r["l_colon_x"]) / mp.mpf(r["l_I"])
    assert abs(ratio - mp.mpf("1.5")) < mp.mpf("1e-48")
    return {"det3_colon_x": mp.nstr(d3, 12), "spread_ratio": mp.nstr(ratio, 20)}


def check_4b():
    r = DATA["theorem_4b_restriction_drop_counterexample"]
    M = [[mp.mpf(x) for x in row] for row in r["M"]]
    D = mp.mpf(r["D"])
    for iv_s in r["int_vertices"]:
        v = [mp.mpf(x) for x in iv_s]
        assert all(c >= 0 for c in v)
        for i in range(4):
            s = sum(M[i][j] * v[j] for j in range(4))
            assert s >= D - mp.mpf("1e-18") * D
    sigma_M = []
    sigma_x = []
    for f in r["faces"]:
        i = f["coord"]
        vs = [[mp.mpf(x) for x in v] for v in f["vertices"]]
        q = [sum(v[j] for v in vs) / (mp.mpf(3) * D) for j in range(4)]
        assert abs(q[i]) == 0
        eq_err = abs(sum(M[i][j] * q[j] for j in range(4)) - mp.mpf(1))
        assert eq_err < mp.mpf("1e-45")
        off_M = [sum(M[k][j] * q[j] for j in range(4)) - mp.mpf(1) for k in range(4) if k != i]
        off_x = [q[j] for j in range(4) if j != i]
        min_M = min(off_M)
        min_x = min(off_x)
        assert min_M > mp.mpf("0.1")
        assert min_x > mp.mpf("1e-6")
        sigma_M.append(mp.nstr(min_M, 12))
        sigma_x.append(mp.nstr(min_x, 12))
    return {
        "min_matrix_slack_sigma_M": sigma_M,
        "min_coord_slack_sigma_x": sigma_x,
        "num_vertices": len(r["int_vertices"]),
    }


def main():
    mp.dps = 50
    out4a = check_4a()
    out4b = check_4b()
    print("[PASS 50-dps] 4(a):", json.dumps(out4a))
    print("[PASS 50-dps] 4(b):", json.dumps(out4b))


if __name__ == "__main__":
    main()
