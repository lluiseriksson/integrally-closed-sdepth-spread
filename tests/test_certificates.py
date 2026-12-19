"""Pytest suite for exact certificates, AST zero-float gate, and decompositions."""

import ast
import json
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float_verify_script():
    """Verify scripts/verify_zero_float.py contains zero floats, numpy, scipy, or random."""
    src = (ROOT / "scripts" / "verify_zero_float.py").read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_consts = 0
    float_calls = 0
    banned_imports = 0
    banned_names = {"numpy", "scipy", "random", "math"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_consts += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root_name = alias.name.split(".")[0]
                if root_name in {"numpy", "scipy", "random"}:
                    banned_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in {"numpy", "scipy", "random"}:
                banned_imports += 1
    assert (float_consts, float_calls, banned_imports) == (0, 0, 0), (
        f"AST gate failed: {(float_consts, float_calls, banned_imports)}"
    )


def test_results_json_exists_and_consistent():
    data = json.loads((ROOT / "data" / "results.json").read_text(encoding="utf-8"))
    assert data["theorem_2_two_reduction"]["cases_verified"] == 24
    assert data["theorem_3_rank3_and_decompositions"]["subsets_checked"] == 255
    assert data["theorem_3_rank3_and_decompositions"]["max_rank3_antichain_size"] == 4
    assert data["theorem_3_rank3_and_decompositions"]["distinct_classes_count"] == 1
    assert data["theorem_4a_colon_counterexample"]["l_I"] == 2
    assert data["theorem_4a_colon_counterexample"]["l_colon_x"] == 3
    assert data["theorem_4a_colon_counterexample"]["l_sat_x"] == 2
    assert data["theorem_4b_restriction_drop_counterexample"]["num_vertices"] == 15
    assert data["theorem_4b_restriction_drop_counterexample"]["l_I"] == 3
    assert data["theorem_4b_restriction_drop_counterexample"]["l_restrictions"] == [3, 3, 3, 3]


def test_theorem_2_extra_edge_cases():
    # Edge case: b|_A == 0 and a|_B == 0 (purely disjoint supports, E empty)
    for n, a, b in [
        (2, (1, 0), (0, 1)),
        (3, (2, 0, 0), (0, 1, 2)),
        (4, (2, 0, 0, 0), (0, 2, 2, 2)),
        (4, (1, 0, 2, 0), (0, 2, 2, 1)),  # E = {2}
        (4, (2, 0, 0, 1), (0, 1, 1, 1)),  # E = {3}
    ]:
        G = vzf.closure_2gen_exact(a, b, n)
        g = tuple(max(a[i], b[i]) for i in range(n))
        d_I = vzf.verify_exact_box_partition(
            vzf.decompose_2reduction_ideal(G, n),
            lambda u: any(vzf.mon_div(u, m) for m in G),
            g,
            n,
        )
        d_Q = vzf.verify_exact_box_partition(
            vzf.decompose_2reduction_quotient(a, b, G, n),
            lambda u: not any(vzf.mon_div(u, m) for m in G),
            g,
            n,
        )
        assert d_I >= n - 1
        assert d_Q >= n - 2


def test_theorem_4b_exact_integer_certificates():
    data = json.loads((ROOT / "data" / "results.json").read_text(encoding="utf-8"))
    r = data["theorem_4b_restriction_drop_counterexample"]
    M = r["M"]
    D = int(r["D"])
    # Check diagonal zeros and strict positivity off-diagonal
    for i in range(4):
        assert M[i][i] == 0
        for j in range(4):
            if i != j:
                assert M[i][j] > 0
    # Check all 15 vertices satisfy M v >= D and v >= 0
    for iv_s in r["int_vertices"]:
        v = [int(x) for x in iv_s]
        assert all(c >= 0 for c in v)
        for i in range(4):
            assert sum(M[i][j] * v[j] for j in range(4)) >= D
    # Check all 4 faces have 3 vertices with exact equality, v_i = 0, and nonzero 3x3 det
    for f in r["faces"]:
        i = f["coord"]
        assert f["num_vertices"] == 3
        assert f["rank"] == 3
        assert int(f["det3_omit_i"]) != 0
        for vs in f["vertices"]:
            v = [int(x) for x in vs]
            assert v[i] == 0
            assert sum(M[i][j] * v[j] for j in range(4)) == D
        # Verify strict interior centroid
        vs_int = [[int(x) for x in vs] for vs in f["vertices"]]
        for j in range(4):
            s = sum(v[j] for v in vs_int)
            if j == i:
                assert s == 0
            else:
                assert s > 0
        for k in range(4):
            sk = sum(M[k][j] * sum(v[j] for v in vs_int) for j in range(4))
            if k == i:
                assert sk == 3 * D
            else:
                assert sk > 3 * D


def test_theorem_4a_exact_integer_certificates():
    data = json.loads((ROOT / "data" / "results.json").read_text(encoding="utf-8"))
    r = data["theorem_4a_colon_counterexample"]
    G = r["G"]
    w = r["w_I"]
    assert [sum(w[i] * v[i] for i in range(4)) for v in G] == [9, 11, 10, 9]
    Gc = r["G_colon_x"]
    wc = r["w_colon_x"]
    assert all(x > 0 for x in wc)
    assert [sum(wc[i] * v[i] for i in range(4)) for v in Gc] == [9, 9, 9, 9]
    # Verify exact 3x3 minor of Gc rows 0, 1, 3 on cols 0, 1, 2 is nonzero
    a, b, c = Gc[0], Gc[1], Gc[3]
    det = (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    )
    assert det != 0
