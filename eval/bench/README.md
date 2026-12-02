# Gate benchmark

`bench.py` measures the gate at growing world sizes; `RESULTS.md` has the results and how they were taken. The
scripts are Linux-only: every measured command runs under `bash` with `ulimit -v`, `nice` and `timeout`, and peak
memory comes from GNU time (`/usr/bin/time -f`). They do not run on macOS or Windows.
