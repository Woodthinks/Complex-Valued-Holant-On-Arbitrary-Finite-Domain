"""Check the optional complexity consequences using both Lean projects.

The LP staging and source-pin checks are adapted from the companion's
Compatibility/check.py. All transient sources are private to this run.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
BUILD = Path(".lake/build/lib/lean")
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("dichotomy", type=Path, help="root of the compiled Dichotomy Lean project")
options = parser.add_mutually_exclusive_group(required=True)
options.add_argument("--countinglib", type=Path, help="locked CountingLib source tree or ZIP")
options.add_argument("--lp-objects", type=Path, action="append",
                     help="prebuilt paths with CountingLP and Full.olean, repeat if separate")
parser.add_argument("--lean", default=shutil.which("lean") or "lean")
parser.add_argument("--framework-build", type=Path, default=ROOT / BUILD)
parser.add_argument("--holant-build", type=Path)
parser.add_argument("--packages", type=Path)
parser.add_argument("--check-files", action="store_true")
args = parser.parse_args()
DICH = args.dichotomy.resolve()
HERE = DICH / "Compatibility"
LP = HERE / "LinearProgramming"
subprocess.run([sys.executable, "-B", "verify.py", "--check-files", "--compare", str(DICH)],
               cwd=ROOT, check=True)
for name in ("lean-toolchain",):
    if (ROOT / name).read_text().strip() != (DICH / name).read_text().strip():
        raise SystemExit(f"Toolchain mismatch at {name}")
manifest = json.loads((DICH / "lake-manifest.json").read_text(encoding="utf-8"))
if manifest["packages"] != json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]:
    raise SystemExit("Different dependency locks")
packages = args.packages or DICH / ".lake/packages"
paths = [(args.holant_build or DICH / BUILD).resolve(), args.framework_build.resolve()]
paths += [(packages / dep["name"] / BUILD).resolve() for dep in manifest["packages"]]
data = {}
if args.countinglib:
    active = set()
    selected = ["LP"]
    source = args.countinglib.resolve()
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
    clients = ("Simulate", "Bytes", "Encoding", "Implementation", "Solver", "Flag", "Full")
    for client in clients:
        name = f"Compatibility/LinearProgramming/{client}.lean"
        data[name] = (DICH / name).read_bytes()
else:
    paths = [p.resolve() for p in args.lp_objects] + paths
    for item in ("Compatibility/LinearProgramming/Full.olean",
                 "CountingLP/Holant/Proofs/LinearProgramming/RawSource.olean"):
        if not any((p / item).is_file() for p in paths):
            raise SystemExit(f"Missing {item}")
if args.check_files:
    print("Companion inputs checked.")
    sys.exit(0)
pin = (ROOT / "lean-toolchain").read_text().strip().rsplit(":v", 1)[-1]
if f"version {pin}," not in subprocess.check_output([args.lean, "--version"], text=True):
    raise SystemExit(f"Expected Lean {pin}")
with tempfile.TemporaryDirectory(prefix="framework-companion-") as work:
    tmp = Path(work)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([work, *map(str, paths)])
    env["PATH"] = os.pathsep.join([str(Path(args.lean).resolve().parent), env["PATH"]])
    env.setdefault("LEAN_NUM_THREADS", "1")
    data["Companion.lean"] = (ROOT / "Compatibility/Companion.lean").read_bytes()
    for name, contents in data.items():
        source = tmp / name
        source.parent.mkdir(exist_ok=True, parents=True)
        source.write_bytes(contents)
        command = [args.lean, "-j1", "-DElab.async=false", "-DautoImplicit=false"]
        if not name.startswith("CountingLP/"):
            command.append("-DwarningAsError=true")
        print(name, flush=True)
        subprocess.run([*command, "-o", str(source.with_suffix(".olean")), name],
                       cwd=tmp, env=env, check=True)
print("Companion implications and transitive axiom audit passed.")
