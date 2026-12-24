"""Erdős #689. Check the source boundary, statements and reachable Lean terms."""
import hashlib
import json
import re


# Keys are relative to the project root. Only the supplementary lexical pass
# sees these eight single-token omissions. The build always uses original bytes.
LEXICAL = {
    "Proofs/PrimeNumberTheoremAnd/Wiener.lean": (
        "061ba03ccf80e1593b28cbb5a9b3c341c7a99d29d823c7487fe83149d802f9d5",
        {326: "sorry", 346: "sorry"}),
    "Proofs/PrimeNumberTheoremAnd/Tactic/AdditiveCombination.lean": (
        "ea898bb0a4889d82fe4b94b7052daa73083d1f3aa3cddb5336f0513580a17040",
        {172: "axiom", 173: "axiom"}),  # nested documentation
    "Proofs/Architect/CollectUsed.lean": (
        "921633f79fef58cf0d8540477785c4d9213608642685c21733dd3c61855d154d",
        {72: "sorryAx"}),  # quoted name
    "Proofs/Architect/Output.lean": (
        "ef52349573a02ff0714638fb47dfaf335c8c8a8c8b98192d3fc4d190ef4923d3",
        {65: "sorryAx"}),  # quoted name
    "Proofs/Architect/Load.lean": (
        "6ae5e51b0f041d4cba8da31e0d8ff96ffa8ae89bf6dc33d84d7c0349dc92bd34",
        {18: "unsafe"}),  # blueprint loader
    "Proofs/Architect/Tactic.lean": (
        "cd152524b774c063cb382171e00c3b7913c5757063f560b10f9009e79f37f08d",
        {96: "admit"}),  # implementation of the unused sorry_using tactic
}

UPSTREAM = [
    "Erdos689.Palomar.eventual_double_cover",
    "Erdos689.erdos_689_original_statement",
    "Erdos689.officialStatement_unconditional",
    "Erdos689.uniformLocalizedThreePrimeMajorArcLowerBound_unconditional",
    "Erdos689.actualMajorArcExactCanonicalCenterReindex_unconditional",
]
WIENER = "PrimeNumberTheoremAnd.Wiener"
CONTROLS = ["prelim_decay_2", "prelim_decay_3", "decay_alt"]


def _same(got, expected, what):
    if got != expected:
        raise ValueError(f"{what} differs\nexpected {expected}\nfound {got}")


def check_lean_identity(entry, project):
    """The version-1 entry supplies the release name without a toolchain commit."""
    sha = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
    _same((entry["id"], entry["version"], entry["schema_version"]),
          ("PALOMAR-2026-09-20-000002", 1, 3), "registered record")
    _same(entry["formalization"]["lean_toolchain"], "leanprover/lean4:v4.33.1",
          "registered Lean release")
    _same("toolchain_commit" in entry["verification"], False, "schema 3 verification")
    _same(project["lean_commit"], sha, "local Lean release commit")


def for_token_scan(text, name):
    """Match exact file, line and single whole word in the extra lexical screen."""
    if name not in LEXICAL:
        return text
    digest, positions = LEXICAL[name]
    _same(hashlib.sha256(text.encode()).hexdigest(), digest, name)
    lines = text.splitlines(keepends=True)
    for i, token in positions.items():
        lines[i - 1], count = re.subn(rf"\b{token}\b", "", lines[i - 1])
        _same(count, 1, f"{name}:{i} {token}")
    return "".join(lines)


def _one(pattern, text, label):
    hits = re.findall(pattern, text, re.S | re.M)
    _same(len(hits), 1, "number of " + label)
    return " ".join(hits[0].split())


def _statement(source, name):
    return _one(rf"^theorem {re.escape(name)}\s*:\s*(.*?)\s*:= by\b", source, name)


def _imports(source):
    return set(re.findall(r"^(?:(?:public|meta) )*import (\S+)", source, re.M))


def _manifest(folder):
    manifest = json.loads((folder / "source-manifest.json").read_bytes())
    _same(manifest["problem"], 689, "source manifest")
    _same(manifest["allowed_unrelated_placeholders"],
          [{"module": WIENER, "count": 2, "names": CONTROLS[:2]}], "Wiener disclosure")
    sources = manifest["sources"]
    _same(len(sources), 175, "proof source count")
    _same({s["path"] for s in sources},
          {str(p.relative_to(folder)) for p in (folder / "Proofs").rglob("*.lean")},
          "proof source files")
    modules = {}
    for item in sources:
        name, path = item["module"], item["path"]
        _same(path, "Proofs/" + name.replace(".", "/") + ".lean", "module path")
        raw = (folder / path).read_bytes()
        _same(hashlib.sha256(raw).hexdigest(), item["sha256"], path)
        modules[name] = _imports(raw.decode())
        if path in LEXICAL:
            for_token_scan(raw.decode(), path)
    _same(len(modules), len(sources), "distinct modules")
    # Account for the imported Wiener file even though none of the audited
    # mathematical proofs may depend on its two admissions.
    pending = ["ActualOfficialSolution433"]
    reached = set()
    while pending:
        mod = pending.pop()
        if mod in reached:
            continue
        reached.add(mod)
        imports = modules[mod]
        if "Challenge" in imports:
            raise ValueError(f"{mod} imports Challenge")
        pending.extend(imports & modules.keys())
    _same(reached, set(modules), "local modules reachable from Solution")
    _same(WIENER in modules["PrimeNumberTheoremAnd.PerronFormula"], True, "Wiener import")


def compare(folder, catalogue, adapter):
    _manifest(folder)
    fc = catalogue["689.lean"]
    challenge = (folder / "Challenge.lean").read_text()
    solution = (folder / "Solution.lean").read_text()
    proof = folder / "Proofs"
    cap = (proof / "ActualOfficialSolution433.lean").read_text()
    bridge = (proof / "AnalyticBridge.lean").read_text()
    coupling = (proof / "ActualMajorArcFinalCoupling433.lean").read_text()
    _same(_imports(adapter), {"Solution"}, "review import")
    _same(_imports(challenge), {"Mathlib"}, "challenge import")
    _same(_imports(solution), {"ActualOfficialSolution433"}, "solution import")
    _same(_imports(cap), {"ActualMajorArcFinalCoupling433"}, "capstone import")
    target = _statement(fc, "erdos_689")
    _same(_statement(adapter, "erdos_689"), target, "Formal Conjectures target")
    # Spell out the inferred binder type and expand the single pipeline.
    spelled = target.replace("∀ᶠ n in .atTop", "∀ᶠ n : ℕ in Filter.atTop").replace(
        "(Finset.Icc 1 n |>.filter", "((Finset.Icc 1 n).filter")
    for text, name in [(challenge, "eventual_double_cover"),
                       (solution, "eventual_double_cover"),
                       (cap, "erdos_689_original_statement")]:
        _same(_statement(text, name), spelled, name)
    _same(_one(r"^def OfficialStatement : Prop :=\s*(.*?)\n\n", bridge, "OfficialStatement"),
          spelled, "analytic bridge target")
    _same(_one(r"^def Cover \(n : ℕ\) : Prop :=\s*(.*?)\n\n", adapter, "Cover"),
          spelled.removeprefix("∀ᶠ n : ℕ in Filter.atTop, "), "finite covering predicate")
    _same(_one(r"^  exact (\S+)$", solution, "solution application"),
          "_root_.Erdos689.erdos_689_original_statement", "solution application")
    _same(_one(r"^  exact (\S+)$", cap, "capstone application"),
          "officialStatement_unconditional", "capstone application")
    _same(_one(r"^theorem officialStatement_unconditional\s*:(.*?)\n\n",
               coupling, "unconditional assembly"),
          "OfficialStatement := by exact officialStatement_of_actual_exact_center_reindex "
          "actualMajorArcExactCanonicalCenterReindex_unconditional", "unconditional assembly")
    local = ["Review689." + name for name in re.findall(r"^theorem (\w+)", adapter, re.M)]
    _same(re.findall(r"^#print axioms ([\w.]+)$", adapter, re.M),
          UPSTREAM + local, "audit of all named theorems")
    print("Matched the catalogue, challenge, solution, analytic assembly and finite cover.")
    print("Checked the manifest and all 175 locally imported modules, including Wiener.")


# Lean 4.33.1's Environment.replay is the kernel entry point used by
# leanchecker --fresh. Give it only the closed mathematical proof graph here.
CLOSURE = r'''
import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

open Lean

def main (args : List String) : IO Unit := do
  let mod :: targets := args | throw (IO.userError "module and targets required")
  if targets.isEmpty then throw (IO.userError "no roots")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := mod.toName}] {}
  let roots := targets.map String.toName
  let mut work := roots
  let mut selected : Std.HashMap Name ConstantInfo := {}
  while !work.isEmpty do
    let n := work.head!
    work := work.tail
    if selected.contains n then continue
    let some ci := env.constants.find? n | throw (IO.userError s!"missing declaration {n}")
    if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"unsupported declaration {n}")
    if [`sorryAx, `prelim_decay_2, `prelim_decay_3, `decay_alt].contains n then
      throw (IO.userError s!"excluded dependency {n}")
    if let .axiomInfo _ := ci then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw (IO.userError s!"forbidden assumption {n}")
      IO.println s!"Reached axiom {n}"
    selected := selected.insert n ci
    for dep in ci.getUsedConstantsAsSet do
      if !selected.contains dep then work := dep :: work
    match ci with
    | .inductInfo val => work := val.all ++ work
    | .ctorInfo val => work := val.induct :: work
    | .quotInfo _ => work := `Eq :: `Quot :: work
    | _ => pure ()
  let fresh ← (← mkEmptyEnvironment).replay selected
  let kernel := fresh.toKernelEnv
  for (n, _) in selected do
    unless (kernel.find? n).isSome do throw (IO.userError s!"missing replayed declaration {n}")
  IO.println s!"Kernel replayed {selected.size} reachable declarations for {roots.length} reports."
'''


def check_wiener_controls(out, run, reports, expected):
    """Run after the unmodified positive report checker with LEAN_PATH set."""
    probe = "WienerControl.lean"
    (out / probe).write_text(f"import {WIENER}\n" + "".join(
        f"#print axioms {n}\n" for n in CONTROLS))
    data = run(out, "lean", "-j1", probe, capture=True)
    print("Negative controls on the original imported Wiener declarations:")
    print(data)
    for n in CONTROLS:
        pattern = rf"'{re.escape(n)}' depends on axioms:\s*\[([^\]]*)\]"
        row = _one(pattern, data, n)
        if "sorryAx" not in {a.strip() for a in row.split(",")}:
            raise RuntimeError(f"Expected a contaminated proof at {n}")
        line = re.search(pattern, data).group(0)
        try:
            reports(line, [n])
        except RuntimeError as err:
            if "Unexpected dependency" not in str(err):
                raise
        else:
            raise RuntimeError(f"Accepted a contaminated proof at {n}")
    print("Rejected all three contaminated declarations with the standard report checker.")
    (out / "Closure689.lean").write_text(CLOSURE)
    run(out, "lean", "-j1", "-s65520", "--run", "Closure689.lean", "Review689", *expected)
