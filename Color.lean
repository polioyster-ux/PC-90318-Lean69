import Fast
namespace PC90318.Graph.SevenColor
open Local12 Local12.Fast
def pool := (List.range 128).filter fun z => z != 0 && fast z % 2 == 0
def odds := (List.range 128).filter fun z => fast z % 2 == 1
def ok (z b : Nat) := (z &&& b) == 0 || Fast.both z b % 2 == 1
def group (i : Nat) (side : Bool) (z : Nat) :=
  decide (5 ≤ fast z) || (decide (3 ≤ fast z) && bit i z == side)
def meet (S : List Nat) := S.all fun z => S.all fun b => (z &&& b) != 0
def good (C : List Nat) :=
  let U := C ++ (odds.filter fun z => C.all (ok z))
  (List.range 7).any fun i => meet (U.filter (group i true)) && meet (U.filter (group i false))
def nextPool (P : List Nat) (z : Nat) :=
  P.filter fun b => decide (b < z) && Fast.both b z % 2 == 1
def run : Nat → List Nat → List Nat → Bool
  | 0, _, C => good C
  | n+1, P, C => P.all fun z => run n (nextPool P z) (z::C)

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
theorem checked : run 7 pool [] = true := by decide +kernel
#print axioms checked
