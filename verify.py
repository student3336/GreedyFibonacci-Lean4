"""Rebuild the Lean proof, then check examples via the original greedy rule."""
import argparse
from array import array
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
LEAN = os.environ.get("LEAN_EXE", "lean")
THEOREMS = ["earliest","avoids","odd","paired","children","seed_identity","mass_fib","oeis_A403651","book_cutoff","envelope","universal","sharp_values","sharp_stride"]

def run(*args):
    p = subprocess.run([LEAN, *args], cwd=ROOT, capture_output=True, encoding="utf-8")
    text = p.stdout + p.stderr
    print(text, end="")
    if p.returncode or "warning:" in text or "error:" in text:
        raise SystemExit("Lean verification failed")
    return text

def verify():
    src = (ROOT / "Greedy.lean").read_text(encoding="utf-8-sig")
    if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", src):
        raise SystemExit("Unexpected declaration or escape in source")
    if "version 4.19.0," not in run("--version"):
        raise SystemExit("Use the pinned Lean 4.19.0 toolchain")
    log = run("Greedy.lean")
    for name in THEOREMS:
        stem = f"'GreedyFibonacci.{name}' "
        if stem + "does not depend on any axioms" in log:
            continue
        m = re.search(re.escape(stem) + r"depends on axioms:\s*\[([^\]]*)\]", log)
        if not m or set(m[1].split(", ")) - {"propext", "Quot.sound", "Classical.choice"}:
            raise SystemExit(f"Missing or unrecognized axiom report for {name}")
    print("Lean exit code 0. Checked", len(THEOREMS), "declarations.")

def require(test, label):
    if not test:
        raise SystemExit("Failed: " + label)

def direct(limit, reference):
    # No state transitions or Fibonacci predictions are used to generate membership.
    ban = bytearray(limit)
    a = b = count = 0
    prefix = array("I", [0, 0])
    for x in range(1, limit):
        if not ban[x]:
            if a:
                z = 2 * (x + b - a)
                if z < limit:
                    ban[z] = 1
            a, b = b, x
            count += 1
            if count <= len(reference):
                require(reference[count-1] == (count, x), f"OEIS term {count}")
        prefix.append(count)
    require(len(reference) <= count, "reference length")
    return prefix

def numerical(path):
    ref = []
    if path:
        ref = [tuple(map(int, s.split())) for s in path.read_text(encoding="utf-8-sig").splitlines()
               if s.strip() and not s.lstrip().startswith("#")]
        require(len(ref) == 10000, "OEIS table must have 10,000 entries")
    n = 1 << 20
    p = direct(n, ref)
    if ref:
        print("OEIS reference: every one of the first 10,000 terms agrees.")
    err = lambda x: 3*x - 4*p[x]
    f = [0, 1]
    for _ in range(30):
        f.append(f[-1]+f[-2])
    for start, coeff, off in [(12, 9, 0), (100, 75, 3)]:
        i = 0
        while (start << i) <= n:
            require(p[start << i] + f[i + off] == coeff << i, f"start {start}, level {i}")
            i += 1
        print(f"Cutoff {start} * 2^m: passed for m = 0..{i-1}.")
    for x in range(12, n+1):
        m = (x//12).bit_length()-1
        require(4*f[m]-2 <= err(x) <= 4*f[m+1]+3, f"envelope at {x}")
    for j in range(1, n//256+1):
        require(err(256*j) == err(128*j)+err(64*j), f"universal at {j}")
    require([err(x) for x in (32,64,128)] == [4,8,8], "sharpness")
    print(f"All cutoffs 12..{n} passed the envelope. All {n//256} complete triples passed.")
    print("E(32), E(64), E(128) = 4, 8, 8. The stride 32 fails.")
    print("Independent numerical checks passed.")

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--oeis", type=Path, help="Optional local b403651.txt (official 10,000 terms)")
    parser.add_argument("--examples-only", action="store_true", help="Skip Lean for a numerical check only")
    args = parser.parse_args()
    if not args.examples_only:
        verify()
    numerical(args.oeis)

