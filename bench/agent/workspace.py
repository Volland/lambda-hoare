"""A task folder, as `runner/lhlrun/harness.py` builds it: `Task.lean`, the sources of its import
closure and the arm's worked examples; the `lh` arm adds a `Cert.lean` skeleton.  The folder
also holds `./check`, which calls `bench/agent/check.py`; the check budget is kept outside the
folder (`.lake/m5/agent/state/`), where the agent's tools cannot reach it."""
from __future__ import annotations

import json
import os
import pathlib
import stat
import tempfile

from common import LHL, ROOT, STATE, lhlrun

CERT_SKELETON = """import LHL.Vcgen.VcgenHelpers
import {program_module}

namespace LambdaHoare.Agent
open LHL LHL.Vcgen LHL.Bench.Textbook {program_ns}

/-- The certificate: one loop invariant per `WHILE` of `main`, in program order. -/
def cert : Annots :=
  [(⟨"main"⟩, {{ spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [] }})]

end LambdaHoare.Agent
"""


def task_of(ident: str):
    family, arm, bench = ident.split("/")
    lr = lhlrun()
    # the lh arm works on the hoare arm's task
    return lr.tasks.load_task(LHL, f"{family}/{'hoare' if arm == 'lh' else arm}/{bench}")


def files_for(ident: str) -> tuple[dict[str, str], dict[str, str]]:
    """The import-closure sources and the worked examples, as `lhlrun` gives them."""
    lr = lhlrun()
    arm = ident.split("/")[1]
    task = task_of(ident)
    files = lr.prompts.task_sources(LHL, task.template_text())
    examples: dict[str, str] = {}
    if arm != "lh":
        paths = lr.prompts.arm_examples(arm)
        examples = lr.prompts.example_sources(lr.prompts.examples_root(), paths, files)
    return files, examples


def build(ident: str, parent: pathlib.Path | None = None) -> pathlib.Path:
    """A fresh task folder for `ident` (`textbook/<arm>/<bench>`)."""
    family, arm, bench = ident.split("/")
    task = task_of(ident)
    files, examples = files_for(ident)
    root = pathlib.Path(tempfile.mkdtemp(prefix=f"lh-attempt-{arm}-{bench}-", dir=parent))
    for rel, text in {**files, **examples}.items():
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)
    (root / "Task.lean").write_text(task.template_text())
    if arm == "lh":
        module = next(l.split()[1] for l in task.template_text().splitlines()
                      if l.startswith("import LHL.Bench."))
        (root / "Cert.lean").write_text(CERT_SKELETON.format(program_module=module,
                                                             program_ns=module))
    check = root / "check"
    check.write_text("#!/bin/sh\nexec python3 -I " + str(ROOT / "bench" / "agent" / "check.py") +
                     f" --ident {ident} --folder \"$(pwd)\"\n")
    check.chmod(check.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
    STATE.mkdir(parents=True, exist_ok=True)
    (STATE / f"{root.name}.json").write_text(json.dumps({"ident": ident, "checks": 0}))
    return root


def state_path(folder: pathlib.Path) -> pathlib.Path:
    return STATE / f"{pathlib.Path(folder).name}.json"


if __name__ == "__main__":  # pragma: no cover
    import sys
    print(build(sys.argv[1], pathlib.Path(os.environ.get("LH_AGENT_DIR", tempfile.gettempdir()))))
