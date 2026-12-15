#!/usr/bin/env python3
"""A negative control for the certificate replay; never modifies the project."""
from pathlib import Path
import json
import subprocess
import sys
import tempfile

base=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as tmp:
    target=Path(tmp)
    target.joinpath('check.py').write_bytes(base.joinpath('check.py').read_bytes())
    tree=json.loads(base.joinpath('balanced_certificate.json').read_text())
    w=tree[0]['left']['left']['w'][0][0]
    assert w[1]!='0'
    w[1]='0'
    target.joinpath('balanced_certificate.json').write_text(json.dumps(tree))
    outcome=subprocess.run([sys.executable,'check.py'],cwd=target,
                           capture_output=True,text=True)
    assert outcome.returncode==1 and 'AssertionError' in outcome.stderr
    print('PASS: independent copy with one positive weight zeroed was rejected (exit 1)')
