#!/usr/bin/env python3
"""Exhaustive static and kernel-level Lean 4.35.0 axiom auditor for GRRamseyUnified."""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import shutil
import subprocess

LEAN_DIR = Path(__file__).resolve().parent
ROOT_LIBS = ("GRRamseyBridge", "GRBreakthrough", "GRBridgeParts")

FORBIDDEN = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("@[extern]", re.compile(r"@\[[^\]]*\bextern\b")),
    ("@[csimp]", re.compile(r"@\[[^\]]*\bcsimp\b")),
    ("@[implemented_by]", re.compile(r"@\[[^\]]*\bimplemented_by\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("partial", re.compile(r"(?m)^[ \t]*(?:private[ \t]+|protected[ \t]+)?partial[ \t]+def\b")),
    ("axiom", re.compile(r"(?m)^[ \t]*(?:private[ \t]+|protected[ \t]+)?axiom\b")),
]
THM_DECL_RE = re.compile(r"(?m)^(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma)\s+([^\s:(]+)")


def strip_lean_comments_and_strings(text: str) -> str:
    out: list[str] = []
    i, n, depth, in_line, in_str = 0, len(text), 0, False, False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_line:
            if ch == "\n":
                in_line = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.extend((" ", " "))
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                out.extend((" ", "\n" if nxt == "\n" else " "))
                i += 2
                continue
            if ch == '"':
                in_str = False
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if ch == "-" and nxt == "-":
            in_line = True
            out.extend((" ", " "))
            i += 2
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            out.extend((" ", " "))
            i += 2
            continue
        if ch == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def audit_static() -> tuple[int, int, int]:
    mods: list[str] = []
    for lib in ROOT_LIBS:
        root_txt = strip_lean_comments_and_strings((LEAN_DIR / f"{lib}.lean").read_text(encoding="utf-8"))
        mods.extend(re.findall(rf"(?m)^\s*import\s+({lib}\.[A-Za-z0-9_.']+)\s*$", root_txt))
    assert len(mods) == 12, f"Expected 12 modules across {ROOT_LIBS}, found {len(mods)}"
    pub_cnt, priv_cnt = 0, 0
    for mod in mods:
        p = LEAN_DIR / Path(*mod.split(".")).with_suffix(".lean")
        cleaned = strip_lean_comments_and_strings(p.read_text(encoding="utf-8"))
        for label, pat in FORBIDDEN:
            m = pat.search(cleaned)
            if m:
                ln = cleaned[: m.start()].count("\n") + 1
                raise AssertionError(f"Forbidden token `{label}` in {p.relative_to(LEAN_DIR)}:{ln}")
        for m in THM_DECL_RE.finditer(cleaned):
            ls = cleaned.rfind("\n", 0, m.start()) + 1
            if re.search(r"\bprivate\b", cleaned[ls : m.end()]):
                priv_cnt += 1
            else:
                pub_cnt += 1
    return len(mods), pub_cnt, priv_cnt


def audit_kernel(skip_build: bool) -> dict[str, int]:
    if shutil.which("lake") is None:
        raise RuntimeError("`lake` executable not found on PATH.")
    if not skip_build:
        subprocess.run(["lake", "build"], cwd=LEAN_DIR, check=True)
    subprocess.run(["lake", "env", "lean", "CheckAxioms.lean"], cwd=LEAN_DIR, check=True)

    metaprog = """import Lean
import GRRamseyBridge
import GRBreakthrough
import GRBridgeParts

open Lean in
#eval show Elab.Command.CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let prefixes : List String := [
    "GRRamseyBridge.", "_private.GRRamseyBridge.",
    "GRBreakthrough.", "_private.GRBreakthrough.",
    "GRBridgeParts.", "_private.GRBridgeParts."
  ]
  let mut totalThms : Nat := 0
  let mut constructive : Nat := 0
  let mut standard : Nat := 0
  let mut bad : List String := []
  for (name, cinfo) in env.constants.toList do
    let s := name.toString
    let inCore := prefixes.any (fun p => s.startsWith p)
    let isPriv := s.startsWith "_private."
    if inCore && !cinfo.isUnsafe then
      match cinfo with
      | .thmInfo _ =>
        if !(name.isInternal && !isPriv) then
          totalThms := totalThms + 1
          let axs ← collectAxioms name
          if axs.isEmpty then
            constructive := constructive + 1
          else
            standard := standard + 1
          for ax in axs do
            if !allowed.contains ax then
              bad := s!"{name}: [{String.intercalate ", " (axs.toList.map toString)}]" :: bad
      | _ => pure ()
  IO.println s!"COLLECT_AXIOMS_SUMMARY total={totalThms} constructive={constructive} standard={standard} bad={bad.length}"
  if !bad.isEmpty then
    throwError "Forbidden axioms in GRRamseyUnified"
"""
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], input=metaprog, text=True, capture_output=True, cwd=LEAN_DIR, check=True)
    out = proc.stdout + "\n" + proc.stderr
    m = re.search(r"COLLECT_AXIOMS_SUMMARY\s+total=(\d+)\s+constructive=(\d+)\s+standard=(\d+)\s+bad=(\d+)", out)
    if not m:
        raise RuntimeError(f"Missing summary:\n{out}")
    res = {"total": int(m.group(1)), "constructive": int(m.group(2)), "standard": int(m.group(3)), "bad": int(m.group(4))}
    assert res["bad"] == 0 and res["total"] >= 350
    return res


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--static-only", action="store_true")
    ap.add_argument("--skip-build", action="store_true")
    args = ap.parse_args()
    n_mods, pub, priv = audit_static()
    print(f"[OK] Static Lean lint: {n_mods} Init-only modules, {pub + priv} source theorems ({pub} public, {priv} private) — ZERO sorry/admit/native_decide/extern/csimp/unsafe/axiom.")
    if args.static_only:
        return
    res = audit_kernel(skip_build=args.skip_build)
    print(f"[OK] Kernel Lean.collectAxioms & CheckAxioms.lean: {res['total']} `.thmInfo` decls ({res['constructive']} `[]`, {res['standard']} standard, 0 forbidden).")


if __name__ == "__main__":
    main()
