import Order63
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean PC90318.Graph
-- Inspect the transitive dependencies of the final proof from the kernel environment.
run_cmd do
  let env ← getEnv
  let (_, s) := ((CollectAxioms.collect ``orderAtLeast63).run env).run {}
  for ax in s.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  for dep in #[``rankLower, ``adjacencyRank, ``onlyTwelve, ``residualTwelve,
      ``Local12.allCompletions, ``Local12.catalogueComplete, ``Local12.chosenComplete] do
    unless s.visited.contains dep do
      throwError "Dependency missing {dep}"
    logInfo m!"Verified dependency {dep}"
  logInfo m!"Axioms {s.axioms}"

