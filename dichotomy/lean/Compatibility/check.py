"""Check Lean clients against a content-pinned external CountingLib tree."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LP = HERE / "LinearProgramming"

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("source", type=Path, help="CountingLib checkout or GitHub ZIP")
parser.add_argument("--lean", default=shutil.which("lean") or "lean")
parser.add_argument("--packages", type=Path, default=ROOT / ".lake" / "packages")
parser.add_argument("--client", choices=("CountingLib", "Maltsev", "LP", "full", "basic", "all"),
                    default="basic")
parser.add_argument("--holant-build", type=Path, default=ROOT / ".lake/build/lib/lean",
                    help="directory with the compiled local Holant modules")
parser.add_argument("--check-files", action="store_true",
                    help="verify source digests and ordering without invoking Lean")
parser.add_argument("--kernel-replay", choices=("core", "all", "both"),
                    help="replay the theorem imports, the full proof library, or both after compilation")
args = parser.parse_args()
if args.kernel_replay and args.client not in ("full", "all"):
    parser.error("--kernel-replay requires --client full or --client all")
selected = {"basic": ["CountingLib", "Maltsev"],
            "full": ["LP"], "all": ["CountingLib", "Maltsev", "LP"]}.get(args.client, [args.client])
projects = {"CountingLib": {"partition-semantics"},
            "Maltsev": {"complex-csp", "complex-csp-classification"}, "LP": set()}
active = set().union(*(projects[c] for c in selected))
clients = [HERE / f"{c}.lean" for c in selected if c != "LP"]
if "LP" in selected:
    clients += [LP / f"{n}.lean" for n in
                ("Simulate", "Bytes", "Encoding", "Implementation", "Solver", "Flag", "Closed",
                 "Dichotomy", "BookedDichotomy")]
    if args.client in ("full", "all"):
        clients.extend([LP / "Booked.lean", LP / "Full.lean", LP / "Audit.lean"])
manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
paths = [args.holant_build.resolve()]
paths += [(args.packages / dep["name"] / ".lake/build/lib/lean").resolve()
          for dep in manifest["packages"]]
if not args.check_files:
    required = {"Covers"}
    for client in clients:
        required.update(re.findall(r"(?m)^import\s+Holant\.(\w+)", client.read_text(encoding="utf-8")))
    for dep in sorted(required):
        if not (paths[0] / f"Holant/{dep}.olean").is_file():
            raise SystemExit(f"Missing {dep}. Build the local library first (lake build).")
source = args.source.resolve()
if source.is_dir():
    def read(name):
        return (source / name).read_bytes()
else:
    archive = ZipFile(source)
    top = archive.namelist()[0].split("/")[0]
    def read(name):
        return archive.read(f"{top}/{name}")

lock = json.loads((HERE / "countinglib.lock.json").read_text(encoding="utf-8"))
groups = [(False, lock)]
if "LP" in selected:
    groups.append((True, json.loads((LP / "countinglib.lock.json").read_text(encoding="utf-8"))))
data = {}
for lp, spec in groups:
    if spec["commit"] != lock["commit"]:
        raise SystemExit("Inconsistent CountingLib revision")
    modules = {p.split("/", 2)[2][:-5].replace("/", ".") for p in spec["files"]}
    seen = set()
    for path, digest in spec["files"].items():
        project, name = path.split("/", 2)[1:]
        if not lp and project not in active:
            continue
        contents = read(path)
        if sha256(contents).hexdigest() != digest:
            contents = contents.replace(b"\r\n", b"\n")
            if sha256(contents).hexdigest() != digest:
                raise SystemExit(f"Snapshot mismatch for {path}")
        mod = name[:-5].replace("/", ".")
        if lp:
            # Both projects have a Holant.Network module. Qualify file imports
            # in the temporary tree while keeping all declaration names intact.
            def qualify(m):
                dep = m[2]
                if dep in modules:
                    if dep not in seen:
                        raise SystemExit(f"Import order error: {mod} uses {dep}")
                    return m[1] + "CountingLP." + dep
                return m[0]
            contents = re.sub(r"^(.*?\bimport\s+)([A-Za-z_0-9'.]+)", qualify,
                              contents.decode("utf-8"), flags=re.M).encode("utf-8")
            name = "CountingLP/" + name
        if name in data:
            raise SystemExit(f"Duplicate module {name}")
        data[name] = contents
        seen.add(mod)
print(f"CountingLib {lock['commit']}, {len(data)} upstream modules", flush=True)
if args.kernel_replay:
    import kernel_replay
    plans = kernel_replay.prepare(data, args.kernel_replay)
if args.check_files:
    raise SystemExit(0)
with tempfile.TemporaryDirectory(prefix="holant-counting-") as tmp:
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([tmp, *map(str, paths)])
    env["PATH"] = os.pathsep.join([str(Path(args.lean).resolve().parent), env["PATH"]])
    env.setdefault("LEAN_NUM_THREADS", "2")
    def check(name, contents, client=False):
        src = Path(tmp, name)
        src.parent.mkdir(parents=True, exist_ok=True)
        src.write_bytes(contents)
        cmd = [args.lean, "-DautoImplicit=false", "-o", str(src.with_suffix(".olean"))]
        if client:
            cmd.append("-DwarningAsError=true")
        print(name, flush=True)
        subprocess.run([*cmd, name], cwd=tmp, env=env, check=True)
    for name, contents in data.items():
        check(name, contents)
    for file in clients:
        check(file.relative_to(ROOT).as_posix(), file.read_bytes(), client=True)
    if args.kernel_replay:
        kernel_replay.replay(plans, args.lean, env)
print("Client checks passed.", flush=True)
