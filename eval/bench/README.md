# Gate benchmark

`bench.py` measures the gate (`loreproof`), the kernel (`lpk`) and the explainer (`lpx`) at growing world sizes;
`RESULTS.md` has the results and how they were taken. The scripts are Linux-only: every measured command runs under
`bash` with `ulimit -v`, `nice` and `timeout`, peak memory comes from GNU time (`/usr/bin/time -f`), and the
one-core measurement uses `taskset`. They do not run on macOS or Windows.

Each record keeps the command's exit status and the first word of its output, and is flagged when they are not what
the measurement's name says, so that a `submit ok` that was parked for review, or rejected, is never counted as an
applied submit. Measure copies of the binaries (`LOREPROOF_BIN`, `LPK_BIN`, `LPX_BIN`) if anything may rebuild
`target/` during a run; `OLD_LOREPROOF_BIN` names the older gate that writes the old-format worlds of `upgrade`.
