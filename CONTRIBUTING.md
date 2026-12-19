# Contributing to `graham-rothschild-ramsey-bridge`

Before opening a pull request, verify that all three checks exit cleanly with code 0:

```bash
python -B verify_all.py
python -B -m unittest discover -s tests -v
python -B lean/audit_lean_axioms.py
```
