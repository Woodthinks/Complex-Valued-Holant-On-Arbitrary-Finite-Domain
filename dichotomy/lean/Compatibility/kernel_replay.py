"""Build a strictly ordered Lean kernel replay from checked source imports."""
from __future__ import annotations

import graphlib
import re
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LP = "Compatibility.LinearProgramming."
ENTRY = LP + "Full"
IMPORT = re.compile(r"(?m)^(?:(?:public|private|meta) )*import\s+([\w.]+)")


def dependency_graph(upstream: dict[str, bytes]) -> dict[str, set[str]]:
    """Use exactly the qualified imports checked by the CountingLib client."""
    paths = [ROOT / "Holant.lean", *sorted((ROOT / "Holant").rglob("*.lean"))]
    paths += [p for p in sorted((HERE / "LinearProgramming").glob("*.lean"))
              if p.name != "Audit.lean"]
    graph = {}
    for p in paths:
        name = ".".join(p.relative_to(ROOT).with_suffix("").parts)
        graph[name] = set(IMPORT.findall(p.read_text(encoding="utf-8")))
    for name, contents in upstream.items():
        if name.startswith("CountingLP/") and name.endswith(".lean"):
            graph[name[:-5].replace("/", ".")] = set(IMPORT.findall(contents.decode("utf-8")))
    return graph


def manifest(graph: dict[str, set[str]], scope: str) -> tuple[list[str], list[str]]:
    """Compute transitive dependencies. Reject silently trusted project imports."""
    work = [ENTRY] if scope == "core" else list(graph)
    local, external = {}, set()
    while work:
        name = work.pop()
        if name in local:
            continue
        deps = graph[name]
        external.update(deps.difference(graph))
        local[name] = sorted(deps.intersection(graph))
        work.extend(local[name])
    for name in external:
        if name.split(".")[0] not in ("Init", "Lean", "Std", "Mathlib", "Batteries", "Aesop", "Qq"):
            raise ValueError(f"Unresolved project import {name}")
    order = list(graphlib.TopologicalSorter(local).static_order())
    if ENTRY not in order or not any(m.startswith("CountingLP.") for m in order):
        raise ValueError("Incomplete concrete solver or theorem import graph")
    return order, sorted(external)


def prepare(data: dict[str, bytes], selection: str):
    graph = dependency_graph(data)
    scopes = ("core", "all") if selection == "both" else (selection,)
    plans = {}
    for scope in scopes:
        modules, external = manifest(graph, scope)
        print(f"Replay plan ({scope}): {len(modules)} modules, {len(external)} external imports",
              flush=True)
        plans[scope] = modules, external
    return plans


def replay(plans, lean: str, env: dict[str, str]):
    """Run in a separate process after compilation, before temporary files expire."""
    for scope, (modules, external) in plans.items():
        with tempfile.TemporaryDirectory(prefix="holant-replay-") as work:
            for name, rows in (("modules", modules), ("external", external)):
                Path(work, name + ".txt").write_text("\n".join(rows) + "\n",
                                                    encoding="utf-8", newline="\n")
            print(f"Rechecking {scope} with Lean.Replay", flush=True)
            subprocess.run([lean, "-j1", "-DwarningAsError=true", "--run",
                            str(HERE / "Replay.lean"), work], env=env, cwd=ROOT, check=True)
