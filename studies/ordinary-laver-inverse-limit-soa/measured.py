"""Linux resource receipt for one child, with address-space safety cap."""
import os
import resource
import subprocess
import sys
import time

if __name__ == "__main__":
    limit = 1280 * 1024**2
    resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
    os.environ["CUDA_VISIBLE_DEVICES"] = ""
    t = time.monotonic()
    run = subprocess.run(sys.argv[1:], check=False)
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    print("argv", *sys.argv[1:])
    print(f"exit={run.returncode} elapsed_s={time.monotonic()-t:.3f} "
          f"user_s={usage.ru_utime:.3f} maxrss_KiB={usage.ru_maxrss} AS_limit_bytes={limit}")
    sys.exit(run.returncode)
