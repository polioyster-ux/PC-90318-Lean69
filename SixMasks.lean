import Fast
namespace PC90318.Graph.SixMasks
open Local12.Fast
abbrev Masks := List Nat
def labels := [1,2,4,8,16,32]
def allSix := (List.range 64).drop 1
def odd (z : Nat) := six z % 2 == 1
def fit (z w : Nat) := (z &&& w) == 0 || odd (z &&& w)
def orth (z w : Nat) := !odd (z &&& w)
def ok (L : Masks) (z : Nat) := L.all (fit z)
def xorAll (L : Masks) := L.foldl (· ^^^ ·) 0
def sets (pred : Nat → Nat → Bool) : Nat → Masks → List Masks
  | 0, _ => [[]]
  | n+1, P => P.flatMap fun z =>
      (sets pred n (P.filter fun w => decide (z < w) && pred z w)).map (z :: ·)
def parts (a : Masks) (purePart : Bool) (n : Nat) :=
  let P := allSix.filter fun z => odd z != purePart && ok a z
  (sets (if purePart then fit else orth) n P).filter fun g => xorAll g == 63
def row (L : Masks) (i : Nat) := L.filter fun z => (z &&& i) != 0
def gram (L : Masks) := labels.all fun i => xorAll (row L i) == (63 ^^^ i)

-- A nonempty intersection with a side group forces even intersection on its six labels.
def active (g : Masks) (z : Nat) := g.all (orth z)
def allowedBoth (a b c q : Masks) (z : Nat) :=
  !odd z && ok q z &&
    (ok a z || active a z) && (ok b z || active b z) && (ok c z || active c z) &&
    (active a z || active b z || active c z)
def clique (L : Masks) := L.all fun z => L.all fun w => odd (z &&& w)
def test (a b c q : Masks) :=
  let M := a ++ b ++ c ++ q
  let S := allSix.filter fun z => odd z && ok M z
  let T := allSix.filter (allowedBoth a b c q)
  let rare := labels.filter fun i => (row q i).length == 1
  let mask := xorAll rare
  let first := labels.any fun i =>
    decide ((row M i).length ≤ 8) && (row T i).isEmpty && clique (row S i)
  let last := rare.length == 2 &&
    (labels.all fun i => if rare.contains i then (row M i).length == 4 else
      (row M i).length == 6 && (row q i).length == 3 && clique (row S i)) &&
    T.all fun z => decide (six z ≤ 2 * six (z &&& mask))
  first || last
def check (a : Masks) :=
  let groups := [2,4,6].flatMap (parts a false)
  groups.all fun b => groups.all fun c =>
    if b.length + c.length ≤ 8 && (c.all (ok b)) then
      [10,11].all fun n => (parts a true (n - (2+b.length+c.length))).all fun q =>
        if q.all (ok b) && q.all (ok c) && gram (a ++ b ++ c ++ q)
        then test a b c q else true
    else true
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
theorem test15 : check [1,62] = true := by decide +kernel
theorem test33 : check [7,56] = true := by decide +kernel
#print axioms test15
#print axioms test33

def seeds := parts [] false 2
theorem allChecks : seeds.all check = true := by decide +kernel
#print axioms allChecks
end PC90318.Graph.SixMasks
