"""Report Linux peak resident memory including the compiler subprocesses."""

import resource
import subprocess
import sys

if __name__ == "__main__":
    result = subprocess.run(["make", *sys.argv[1:]])
    peak = max(resource.getrusage(who).ru_maxrss for who in
               (resource.RUSAGE_SELF, resource.RUSAGE_CHILDREN))
    print(f"Peak RSS {peak} KiB")
    sys.exit(result.returncode or int(peak >= 250 * 1024))
