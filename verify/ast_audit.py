"""Strict AST audit verifying verify/verify_zero_float.py uses zero floating-point operations."""

import ast
import sys


def audit(path):
    tree = ast.parse(open(path, encoding="utf-8").read(), filename=path)
    float_lits = 0
    float_calls = 0
    float_imports = 0
    bare_divs = 0
    bad_names = {"float", "complex", "math", "numpy", "scipy", "mpmath"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in {"float", "complex"}:
            float_calls += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            bare_divs += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in bad_names:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in bad_names:
                float_imports += 1
    tup = (float_lits, float_calls, float_imports, bare_divs)
    print(f"AST audit {path}: {tup}")
    if tup != (0, 0, 0, 0):
        sys.exit(1)


if __name__ == "__main__":
    audit("verify/verify_zero_float.py")
