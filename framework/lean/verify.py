"""Check the standalone Framework snapshot or rebuild and replay it in isolation.

The compiler setup and Lean comment scanner are adapted from dichotomy/lean/verify.py.
"""
from __future__ import annotations
import argparse
import graphlib
import hashlib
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
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8")
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lean", default=shutil.which("lean") or "lean")
parser.add_argument("--check-files", action="store_true",
                    help="check import closure and shared sources, without running Lean")
parser.add_argument("--packages", type=Path, default=ROOT / ".lake" / "packages",
                    help="path containing the dependencies compiled at the pinned versions")
parser.add_argument("--compare", type=Path, help="optional path to the original dichotomy/lean")
parser.add_argument("--kernel-replay", action="store_true",
                    help="replay compiled project declarations in a clean Lean kernel")
parser.add_argument("--objects", type=Path,
                    help="reuse project oleans at this location for the audit and replay only")
args = parser.parse_args()
env = os.environ.copy()
env.setdefault("LEAN_NUM_THREADS", "1")
env["PATH"] = os.pathsep.join([str(Path(args.lean).resolve().parent), env["PATH"]])

def run(*cmd):
    p = subprocess.run(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    if p.returncode:
        raise RuntimeError(f"Failed ({p.returncode}) {cmd}\n{p.stdout}")
    return p.stdout.strip()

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

def checked_code(src: Path) -> str:
    code = lean_code(src.read_text(encoding="utf-8"))
    if re.search(r'(?m)^\s*(?:axiom|opaque)\s|\b(?:sorry|admit|native_decide)\b', code):
        raise SystemExit(f"Inspect placeholder, opaque declaration or native proof in {src}")
    return code

def digest(p: Path) -> str:
    return hashlib.sha256(p.read_text(encoding="utf-8").encode("utf-8")).hexdigest()

shared = set()
for line in Path("DICHOTOMY.sha256").read_text(encoding="utf-8").splitlines():
    sha, file = line.split("  ", 1)
    shared.add(file)
    if sha != digest(Path(file)):
        raise SystemExit(f"Shared source changed: {file}")
    if args.compare and digest(args.compare / file) != sha:
        raise SystemExit(f"Dichotomy differs at {file}")
if shared != {p.as_posix() for p in Path("Holant").rglob("*.lean")} | {"Compatibility/Replay.lean"}:
    raise SystemExit("Unexpected shared file inventory")
sources = {"Framework": Path("Framework.lean")}
for d in ("Holant", "Framework"):
    for f in sorted(Path(d).rglob("*.lean")):
        sources[".".join(f.with_suffix("").parts)] = f
local = {}
external = set()
for name, path in sources.items():
    imports = set(re.findall(r"(?m)^import\s+([\w.]+)", checked_code(path)))
    local[name] = {i for i in imports if i.split(".")[0] in {"Framework", "Holant"}}
    external.update(imports - local[name])
order = tuple(graphlib.TopologicalSorter(local).static_order())
if set(order) != set(sources):
    raise SystemExit(f"Missing modules: {set(order) - set(sources)}")
used = set()
def visit(n):
    if n in used:
        return
    used.add(n)
    for dep in local[n]:
        visit(dep)
visit("Framework")
if used != set(sources):
    raise SystemExit(f"Unreachable modules: {set(sources)-used}")
checked_code(Path("Audit.lean"))
checked_code(Path("Compatibility/Companion.lean"))
print(f"{len(sources)} modules, including {len(shared)-1} unchanged Holant modules. Import graph checked.")
if args.check_files:
    print("Inventory only. No compilation or proof audit was requested.")
    sys.exit(0)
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


with tempfile.TemporaryDirectory(prefix="framework-check-") as work:
    tmp = Path(work)
    build = args.objects.resolve() if args.objects else tmp
    env["LEAN_PATH"] = os.pathsep.join([str(build), *paths])
    opts = ["-j1", "-DElab.async=false", "-DautoImplicit=false", "-DwarningAsError=true"]
    for i, name in enumerate(order, 1):
        obj = build / sources[name].with_suffix(".olean")
        if args.objects:
            if not obj.is_file():
                raise SystemExit(f"Missing {obj}")
            continue
        obj.parent.mkdir(parents=True, exist_ok=True)
        msg = run(args.lean, *opts, "-o", str(obj), sources[name].as_posix())
        if msg:
            print(msg)
        print(f"[{i}/{len(order)}] {name}", flush=True)
    print(run(args.lean, *opts, "Audit.lean"), flush=True)
    if args.kernel_replay:
        (tmp / "modules.txt").write_text("\n".join(order) + "\n", encoding="utf-8", newline="\n")
        (tmp / "external.txt").write_text("\n".join(sorted(external)) + "\n",
                                          encoding="utf-8", newline="\n")
        print(run(args.lean, "-j1", "--run", "Compatibility/Replay.lean", str(tmp)))
    print("Framework audit passed." if args.objects else "Framework source rebuild and audit passed.")
