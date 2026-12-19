import Group00
import Group01
import Group02
import Group03
import Group04
import Group05
import Group06
import Group07
import Group08
import Group09
import Group10
import Group11

namespace PC90318.Graph
namespace Local12

theorem chosenComplete : Complete chosen := by
  unfold chosen
  refine joinJobs ?_ group11
  refine joinJobs ?_ group10
  refine joinJobs ?_ group09
  refine joinJobs ?_ group08
  refine joinJobs ?_ group07
  refine joinJobs ?_ group06
  refine joinJobs ?_ group05
  refine joinJobs ?_ group04
  refine joinJobs ?_ group03
  refine joinJobs ?_ group02
  refine joinJobs ?_ group01
  exact group00

theorem catalogueClosed : Closed extended := closureByRoutes choiceCheck chosenComplete

theorem catalogueComplete : Covers (Fast.batch ++ remaining) :=
  coverageOfClosure List.mem_cons_self catalogueClosed keepExtended

theorem classification {α : Type} [DecidableEq α] : Classification (α := α) :=
  ofMarked (catalogue catalogueComplete allCompletions)

#print axioms chosenComplete
#print axioms catalogueComplete
#print axioms classification
end Local12

/-- PC-90318. The two graph tests together with connectedness, odd order
and more than three vertices force at least 63 vertices. -/
theorem orderAtLeast63 {α : Type} (G : Graph α) [DecidableEq α]
    (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (order : 3 < G.V.length) : 63 ≤ G.V.length :=
  G.boundOfClassification Local12.classification flat conn odd order

#check orderAtLeast63
#print axioms orderAtLeast63
end PC90318.Graph
