"""Rebuild Holant's sources in isolation, using existing Mathlib object files."""
from __future__ import annotations
import argparse
import concurrent.futures as cf
import graphlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
os.chdir(ROOT)
if hasattr(sys.stdout, 'reconfigure'):
    sys.stdout.reconfigure(encoding="utf-8")
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lean", default=shutil.which("lean") or "lean")
parser.add_argument("--check-files", action="store_true",
                    help="check the toolchain, source inventory and import graph without compiling proofs")
parser.add_argument("--packages", type=Path, default=ROOT / ".lake" / "packages",
                    help="path to the directory containing the compiled Lake packages")
parser.add_argument("--countinglib", type=Path,
                    help="check the concrete final theorem with this pinned CountingLib checkout or ZIP")
parser.add_argument("-j", "--jobs", type=int, default=1)
parser.add_argument("--kernel-replay", choices=("core", "all", "both"),
                    help="after compiling the LP theorem, replay its kernel declarations")
args = parser.parse_args()
if args.kernel_replay and args.countinglib is None:
    parser.error("--kernel-replay requires --countinglib")
replay_args = ["--kernel-replay", args.kernel_replay] if args.kernel_replay else []
env = os.environ.copy()
env.setdefault("LEAN_NUM_THREADS", "2")
env["PATH"] = os.pathsep.join([str(Path(args.lean).resolve().parent), env["PATH"]])
def run(*cmd):
    p = subprocess.run(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if p.returncode:
        raise RuntimeError(f"Failed ({p.returncode}) {cmd}\n{p.stdout}")
    return p.stdout.strip()

pin = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip().rsplit(":v", 1)[-1]
version = run(args.lean, "--version")
print(version, flush=True)
if f"version {pin}," not in version:
    raise SystemExit(f"Expected Lean {pin}")
manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
paths = []
for dep in manifest["packages"]:
    pkg = (args.packages / dep["name"]).resolve()
    build = pkg / ".lake" / "build" / "lib" / "lean"
    if not pkg.is_dir():
        raise SystemExit(f"Missing dependency {pkg}. Install dependencies or use --packages.")
    if build.is_dir():
        paths.append(str(build))
    head = pkg / ".git" / "HEAD"
    if head.is_file():
        rev = head.read_text().strip()
        if rev.startswith("ref: "):
            ref = head.parent / rev[5:]
            rev = ref.read_text().strip() if ref.is_file() else ""
        if rev and rev != dep["rev"]:
            raise SystemExit(f"Different revision for {dep['name']}: {rev}")
    if dep["name"] == "mathlib":
        if not (build / "Mathlib").is_dir():
            raise SystemExit("Mathlib object files missing. Run lake exe cache get first.")
        print("Mathlib lock", dep["rev"], flush=True)

def lean_code(text: str) -> str:
    """Ignore prose in nested block comments and line comments during source checks."""
    # Keep literal contents intact so comment markers in strings are not consumed.
    tokens = re.compile(r'"(?:[^"\\]|\\.)*"|--[^\n]*|/-|-/')
    comments = re.compile(r'/-|-/')
    start = offset = depth = 0
    result = []
    while True:
        m = (comments if depth else tokens).search(text, offset)
        if m is None:
            break
        token = m.group()
        if token == '/-':
            if not depth:
                result.append(text[start:m.start()])
            depth += 1
        elif token == '-/' and depth:
            depth -= 1
            if not depth:
                result.append(" ")
                start = m.end()
        elif token.startswith('--'):
            result.append(text[start:m.start()])
            start = m.end()
        offset = m.end()
    if depth:
        raise ValueError("Unterminated block comment")
    return ''.join(result) + text[start:]

sources = {"Holant": Path("Holant.lean")}
for p in sorted(Path("Holant").rglob("*.lean")):
    sources[".".join(p.with_suffix("").parts)] = p
def checked_code(src: Path) -> str:
    code = lean_code(src.read_text(encoding="utf-8"))
    if re.search(r'(?m)^\s*(?:axiom|opaque)\s|\b(?:sorry|admit|native_decide)\b', code):
        raise SystemExit(f"Inspect placeholder, opaque declaration or native proof in {src}")
    return code

audits = ("Audit.lean", "AuditTerminal.lean")
for audit in audits:
    checked_code(Path(audit))
if args.countinglib is not None:
    for client in sorted(Path("Compatibility/LinearProgramming").glob("*.lean")):
        checked_code(client)

deps = {}
for name, src in sources.items():
    deps[name] = set(re.findall(r"(?m)^import\s+(Holant(?:\.\w+)+)", checked_code(src)))
if deps["Holant"] != set(sources) - {"Holant"}:
    raise SystemExit("Root imports do not match the files under Holant/")
missing = set().union(*deps.values()) - set(sources)
if missing:
    raise SystemExit(f"Missing local Lean modules: {sorted(missing)}")
total = len(sources)
if args.check_files:
    tuple(graphlib.TopologicalSorter(deps).static_order())
    print(f"Source inventory and import graph checked for {total} modules. No proof compilation requested.")
    if args.countinglib is not None:
        subprocess.run([sys.executable, "-B", "Compatibility/check.py",
                        str(args.countinglib.resolve()), "--client", "full", "--check-files",
                        "--lean", args.lean, "--packages", str(args.packages.resolve()), *replay_args],
                       cwd=ROOT, check=True)
    sys.exit(0)
with tempfile.TemporaryDirectory(prefix="holant-check-") as work:
    # LEAN_PATH deliberately excludes all existing Holant build products.
    env["LEAN_PATH"] = os.pathsep.join([work, *paths])
    def check(name):
        out = Path(work) / sources[name].with_suffix(".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        msg = run(args.lean, "-DElab.async=false", "-DautoImplicit=false", "-DwarningAsError=true",
                  "-o", str(out), str(sources[name]))
        return name, msg

    scheduler = graphlib.TopologicalSorter(deps)
    scheduler.prepare()
    done = 0
    with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        active = set()
        while scheduler.is_active():
            active.update(pool.submit(check, name) for name in scheduler.get_ready())
            ready, active = cf.wait(active, return_when=cf.FIRST_COMPLETED)
            for job in ready:
                name, msg = job.result()
                if msg:
                    print(msg)
                scheduler.done(name)
                done += 1
                print(f"[{done}/{total}] {name}", flush=True)
    for audit in audits:
        print(run(args.lean, "-DautoImplicit=false", "-DwarningAsError=true", audit))
    if args.countinglib is not None:
        subprocess.run([sys.executable, "-B", "Compatibility/check.py",
                        str(args.countinglib.resolve()), "--client", "full",
                        "--holant-build", work, "--lean", args.lean,
                        "--packages", str(args.packages.resolve()), *replay_args], cwd=ROOT, check=True)
        print("Full theorem and dependency audit passed.")
    else:
        print("Local Holant build and audit passed. Supply --countinglib for the concrete LP theorem.")
