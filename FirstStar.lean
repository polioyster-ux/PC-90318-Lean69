import Pool
namespace PC90318.Graph.Local12

-- One actual eleven-column star. Kernel reduction checks every candidate.
def firstStar : List Nat := [15,503,519,1031,1661,1677,1805,1947,1963,1995,2049]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem firstChecked : Window.verify firstStar allMasks (.step .reject) = true := by
  decide +kernel

theorem firstImpossible {F : List Nat} (h : Table F) (e : star F = firstStar) : False := by
  have w := start h
  rw [e] at w
  have bad := firstChecked
  rw [Window.verify,Window.verify,w.narrow.grow.feasible] at bad
  contradiction

#print axioms firstChecked
#print axioms firstImpossible
end PC90318.Graph.Local12
