import Order69
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean PC90318.Graph
-- Inspect the transitive dependencies of the final proof from the kernel environment.
run_cmd do
  let env ← getEnv
  let (_, s) := ((CollectAxioms.collect ``orderAtLeast69).run env).run {}
  for ax in s.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  for dep in #[``residual67, ``excludeFour67, ``Iso16.impossible, ``Ten.impossible,
      ``SixMasks.allChecks, ``Ten.tested, ``adjacencyRank67] do
    unless s.visited.contains dep do
      throwError "Dependency missing {dep}"
    logInfo m!"Verified dependency {dep}"
  logInfo m!"Axioms {s.axioms}"

