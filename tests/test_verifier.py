#!/usr/bin/env python3
"""Positive verification, AST zero-float/stdlib audit, and tamper-rejection tests."""
from __future__ import annotations

import ast
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
import verify_all as root_verifier  # noqa: E402


class TestGrahamRothschildRamseyBridge(unittest.TestCase):
    def test_01_ast_zero_float_and_stdlib_only(self) -> None:
        allowed_mods = {
            "__future__", "argparse", "ast", "collections", "fractions",
            "hashlib", "itertools", "json", "math", "os", "pathlib",
            "re", "subprocess", "sys", "time", "typing",
        }
        allowed_math_attrs = {"comb", "gcd", "isqrt"}
        verifiers = [
            ROOT / "verify_all.py",
            ROOT / "part_a_hypergraph" / "verify_all.py",
            ROOT / "part_b_breakthrough" / "verify_all_bridge.py",
            ROOT / "part_c_gr_bridge" / "verify_all.py",
        ]
        for vp in verifiers:
            tree = ast.parse(vp.read_text(encoding="utf-8"), filename=str(vp))
            for node in ast.walk(tree):
                if isinstance(node, ast.Constant) and isinstance(node.value, float):
                    self.fail(f"Float literal in {vp}: {node.value}")
                if isinstance(node, ast.Name) and node.id == "float":
                    self.fail(f"float() call in {vp}")
                if isinstance(node, ast.Import):
                    for al in node.names:
                        self.assertIn(al.name.split(".")[0], allowed_mods, f"Forbidden import {al.name} in {vp}")
                elif isinstance(node, ast.ImportFrom):
                    mod = (node.module or "").split(".")[0]
                    self.assertIn(mod, allowed_mods, f"Forbidden import {mod} in {vp}")
                    if mod == "math":
                        for al in node.names:
                            self.assertIn(al.name, allowed_math_attrs, f"Float math.{al.name} in {vp}")
                elif isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) and node.value.id == "math":
                    self.assertIn(node.attr, allowed_math_attrs, f"Float math.{node.attr} in {vp}")

    def test_02_golomb_and_manifest_pass(self) -> None:
        self.assertEqual(root_verifier.verify_manifest(ROOT), 51)
        self.assertEqual([root_verifier.exact_golomb_length(k) for k in range(1, 8)], [0, 1, 3, 6, 11, 17, 25])

    def test_03_tamper_manifest_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            shutil.copytree(ROOT / "part_a_hypergraph", tmp / "part_a_hypergraph")
            shutil.copytree(ROOT / "part_b_breakthrough", tmp / "part_b_breakthrough")
            shutil.copytree(ROOT / "part_c_gr_bridge", tmp / "part_c_gr_bridge")
            shutil.copytree(ROOT / "lean", tmp / "lean", ignore=shutil.ignore_patterns(".lake"))
            shutil.copy2(ROOT / "manifest.json", tmp / "manifest.json")
            target = tmp / "part_b_breakthrough" / "certificates" / "CERT_01_gr_exact_and_sidon.json"
            target.write_bytes(target.read_bytes() + b" ")
            with self.assertRaises(AssertionError):
                root_verifier.verify_manifest(tmp)

    def test_04_tamper_drup_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td) / "part_b"
            shutil.copytree(ROOT / "part_b_breakthrough", tmp)
            drup = tmp / "certificates" / "drup" / "GR_1_2_1_2_n5_unrestricted.drup"
            drup.write_bytes(b"1 2 0\n")
            res = subprocess.run([sys.executable, "-B", str(tmp / "verify_all_bridge.py")], cwd=str(tmp), capture_output=True, text=True)
            self.assertNotEqual(res.returncode, 0)

    def test_05_full_master_suite_passes(self) -> None:
        res = subprocess.run([sys.executable, "-B", str(ROOT / "verify_all.py")], cwd=str(ROOT), capture_output=True, text=True)
        self.assertEqual(res.returncode, 0, msg=res.stdout + "\n" + res.stderr)


if __name__ == "__main__":
    unittest.main()
