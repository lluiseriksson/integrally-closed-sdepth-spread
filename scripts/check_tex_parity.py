#!/usr/bin/env python3
"""Parse actual TeX cells, Lean declarations/count, and JSON constants in paper/main.tex."""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
tex_path = ROOT / "paper" / "main.tex"
json_path = ROOT / "data" / "results.json"
audit_path = ROOT / "lean" / "AuditAxioms.lean"
lean_path = ROOT / "lean" / "IntegrallyClosedSdepth.lean"

tex = tex_path.read_text(encoding="utf-8")
data = json.loads(json_path.read_text(encoding="utf-8"))
audit = audit_path.read_text(encoding="utf-8")
lean_src = lean_path.read_text(encoding="utf-8")

errors = []

# 1. Check author spelling and zero forbidden dashes
if "Lluis Eriksson" not in tex:
    errors.append("Missing exact author name 'Lluis Eriksson'")
if "Lluís" in tex or "Llu\\'is" in tex:
    errors.append("Found tilde/accent in author name")
in_verb = False
for idx, line in enumerate(tex.splitlines(), 1):
    if r"\begin{verbatim}" in line:
        in_verb = True
    if r"\end{verbatim}" in line:
        in_verb = False
    check_line = line.replace("--fresh", "") if in_verb else line
    if "--" in check_line or "\u2014" in check_line or "\u2013" in check_line:
        errors.append(f"Forbidden dash on line {idx}: {line}")

# 2. Check no hardcoded 40-hex commit SHAs in paper/main.tex
shas = re.findall(r"\b[0-9a-f]{40}\b", tex)
if shas:
    errors.append(f"Hardcoded commit SHAs found in paper/main.tex: {shas}")

# 3. Check exact Lean decl table parity against AuditAxioms.lean
audited_decls = [
    m.group(1) for m in re.finditer(r"^#print\s+axioms\s+(\S+)\s*$", audit, re.MULTILINE)
]
if not audited_decls:
    errors.append("No #print axioms found in lean/AuditAxioms.lean")

lt_match = re.search(r"\\begin\{longtable\}.*?\\endhead\s*(.*?)\\bottomrule", tex, re.DOTALL)
if not lt_match:
    errors.append("Could not find Lean declaration longtable in Appendix B")
    tex_decls = []
else:
    body = lt_match.group(1)
    tex_decls = []
    for row in body.splitlines():
        row = row.strip()
        if not row or not row.startswith(r"\texttt{"):
            continue
        m = re.match(r"\\texttt\{([^}]+)\}\s*&", row)
        if m:
            tex_decls.append(m.group(1).replace(r"\_", "_"))
        else:
            errors.append(f"Unparseable longtable row: {row}")

if tex_decls != audited_decls:
    missing = set(audited_decls) - set(tex_decls)
    extra = set(tex_decls) - set(audited_decls)
    errors.append(f"Lean decl mismatch: len tex={len(tex_decls)} vs audit={len(audited_decls)}; missing={missing}; extra={extra}")

# Verify declared count "42" matches len(audited_decls)
n_decl = len(audited_decls)
if f"${n_decl}$ audited declarations" not in tex or f"${n_decl}$ declarations" not in tex:
    errors.append(f"TeX does not consistently state {n_decl} audited declarations")

# 4. Check zero sorry/axiom/native_decide in Lean code (ignoring comments)
lean_no_block = re.sub(r"/-.*?-/", "", lean_src, flags=re.DOTALL)
lean_no_comments = re.sub(r"--.*", "", lean_no_block)
bad_lean = re.findall(r"\b(sorry|admit|axiom|unsafe|implemented_by|extern|native_decide)\b", lean_no_comments)
if bad_lean:
    errors.append(f"Forbidden Lean keywords in code: {bad_lean}")

# 5. Verify exact Theorem 4(b) constants (D, all 15 vertices, all 4 determinants)
t4b = data["theorem_4b_restriction_drop_counterexample"]
if t4b["D"] not in tex:
    errors.append("Scaling denominator D missing from paper/main.tex")
for idx, v in enumerate(t4b["int_vertices"]):
    for coord_idx, val in enumerate(v):
        if val not in tex:
            errors.append(f"Vertex v_{idx}[{coord_idx}]={val} missing from paper/main.tex")
for f in t4b["faces"]:
    if f["det3_omit_i"] not in tex:
        errors.append(f"Face F_{f['coord']} det3 missing from paper/main.tex")

# 6. Verify exact Theorem 4(b) vertex table cells match JSON verbatim
vert_rows = re.findall(r"\$v_\{(\d+)\}\$\s*&\s*\\texttt\{(\d+)\}\s*&\s*\\texttt\{(\d+)\}\s*&\s*\\texttt\{(\d+)\}\s*&\s*\\texttt\{(\d+)\}", tex)
if len(vert_rows) != len(t4b["int_vertices"]):
    errors.append(f"Parsed {len(vert_rows)} vertex rows vs {len(t4b['int_vertices'])} expected")
else:
    for row in vert_rows:
        idx = int(row[0])
        vals = list(row[1:])
        if vals != t4b["int_vertices"][idx]:
            errors.append(f"Vertex v_{idx} table cell mismatch: {vals} != {t4b['int_vertices'][idx]}")

# 7. Verify Theorem 3(c) column patterns verbatim
for col in data["theorem_3_rank3_and_decompositions"]["unique_class_columns"]:
    pat = f"({','.join(str(x) for x in col)})"
    if pat not in tex:
        errors.append(f"Theorem 3(c) column pattern {pat} missing from paper/main.tex")

# 8. Verify single \documentclass
if tex.count(r"\documentclass") != 1:
    errors.append(f"Expected exactly 1 \\documentclass, found {tex.count(r'\\documentclass')}")

if errors:
    for e in errors:
        print("PARITY ERROR:", e, file=sys.stderr)
    sys.exit(1)

print(f"PASS: check_tex_parity.py verified {n_decl} Lean decls, 15 vertex rows (60 entries), 4 face det3s, D, 4 column patterns, 0 dashes, 0 SHAs.")
