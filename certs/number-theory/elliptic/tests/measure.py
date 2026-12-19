"""Measure Linux process high-water marks, including compiler descendants."""

from resource import getrusage, RUSAGE_CHILDREN, RUSAGE_SELF
import subprocess
import sys

result = subprocess.run(["make", *sys.argv[1:]])
peak = max(getrusage(RUSAGE_SELF).ru_maxrss, getrusage(RUSAGE_CHILDREN).ru_maxrss)
print(f"Peak RSS {peak} KiB")
sys.exit(result.returncode or int(peak >= 250 * 1024))
