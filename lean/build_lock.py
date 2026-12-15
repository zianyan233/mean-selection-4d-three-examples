#!/usr/bin/env python3
"""Build under the shared lock, recording portable output and statuses."""
import fcntl
import os
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parent
os.chdir(root)
with open("/tmp/math-sprint-lean-build.lock", "a") as lock:
    fcntl.flock(lock, fcntl.LOCK_EX)
    with open("build.log", "w") as out:
        for command in (["lean", "--version"], ["lake", "build", *sys.argv[1:]]):
            print("$ " + " ".join(command), file=out, flush=True)
            with subprocess.Popen(command, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, text=True) as process:
                for line in process.stdout:
                    line = line.replace(str(root)+"/", "")
                    line = re.sub(r"/(?:Users|home)/[^\s:'\"]+", "<host-path>", line)
                    out.write(line)
                    out.flush()
                status = process.wait()
            print(f"exit: {status}", file=out, flush=True)
            if status:
                sys.exit(status)
