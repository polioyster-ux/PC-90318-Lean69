import ShortTrees
import MidTrees
import FinalTrees
namespace PC90318.Graph.Local12
open Lists Fast

theorem solveCons {A : List Nat} {L : List (List Nat)} (h : Solved A) (rest : Solves L) :
    Solves (A :: L) := by
  intro B m
  rcases List.mem_cons.mp m with rfl|u
  · exact h
  · exact rest B u

theorem solvedRemaining : Solves remaining := by
  unfold remaining
  apply solveCons done1
  apply solveCons done2
  apply solveCons done3
  apply solveCons done4
  apply solveCons done5
  apply solveCons done6
  apply solveCons done7
  apply solveCons done8
  apply solveCons done9
  apply solveCons done10
  apply solveCons done11
  apply solveCons done12
  apply solveCons done13
  apply solveCons done14
  apply solveCons done15
  apply solveCons done16
  apply solveCons done17
  apply solveCons done18
  apply solveCons done19
  apply solveCons done20
  apply solveCons done21
  apply solveCons done24
  apply solveCons done25
  apply solveCons done29
  apply solveCons done32
  apply solveCons done34
  apply solveCons done36
  apply solveCons done41
  apply solveCons done47
  apply solveCons done97
  intro A m;contradiction

theorem allCompletions : Solves (batch ++ remaining) := join solvedBatch solvedRemaining

theorem boundOfCoverage {α : Type} (G : Graph α) [DecidableEq α]
    (coverage : Covers (batch ++ remaining))
    (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (order : 3 < G.V.length) : 63 ≤ G.V.length :=
  boundOfRemaining G coverage solvedRemaining flat conn odd order

#print axioms solvedRemaining
#print axioms allCompletions
#print axioms boundOfCoverage
#check boundOfCoverage
end PC90318.Graph.Local12
