import Pool
namespace PC90318.Graph.Local12.Fast
open Walsh

def six (b : Nat) := (0xd6cb23b238dab238da8da691b238da8da6918da691691448 >>> (3*(b%64))) % 8
def fast (b : Nat) := six b + six (b >>> 6)
def both (b c : Nat) := fast (b &&& c)
def pool := (List.range 4096).filter (fun b => [2,4,6,8].contains (fast b))
def compat (b c : Nat) : Bool :=
  if both b c == 0 then decide (fast b + fast c < 12) else both b c % 2 == 1
def avail (A : List Nat) (i : Nat) := pool.filter (fun b =>
  bit i b && (A.contains b || A.all (compat b)))

def lowBits (b : Nat) :=
  (bit 0 b).toNat + (bit 1 b).toNat + (bit 2 b).toNat + (bit 3 b).toNat + (bit 4 b).toNat + (bit 5 b).toNat
theorem sixSmall : ∀ b : Fin 64, six b.val = lowBits b.val := by decide +kernel

theorem sixEq (b : Nat) : six b = lowBits b := by
  have small (n : Nat) (h : n < 64) : six n = lowBits n := sixSmall ⟨n,h⟩
  have t := small (b % 64) (Nat.mod_lt _ (by decide))
  have eq : six (b % 64) = six b := by simp [six]
  rw [eq,show (64 : Nat) = 2^6 by decide] at t
  unfold lowBits bit at *
  simp only [Nat.testBit_mod_two_pow] at t
  simpa using t

theorem fastEq (b : Nat) : fast b = pop b := by
  rw [fast,sixEq,sixEq]
  unfold lowBits bit
  simp only [Nat.testBit_shiftRight]
  change _ = (b.testBit 0).toNat + ((b.testBit 1).toNat + ((b.testBit 2).toNat + ((b.testBit 3).toNat + ((b.testBit 4).toNat + ((b.testBit 5).toNat + ((b.testBit 6).toNat + ((b.testBit 7).toNat + ((b.testBit 8).toNat + ((b.testBit 9).toNat + ((b.testBit 10).toNat + ((b.testBit 11).toNat + (0))))))))))))
  simp only [Nat.add_assoc,Nat.add_zero]


theorem bothEq (b c : Nat) : both b c = shared b c := by
  rw [both,fastEq]
  unfold pop shared size wt overlap
  apply totalEq;intro i _
  simp [bit]

theorem poolEq : pool = allMasks := by simp [pool,allMasks,fastEq]

theorem compatEq (b c : Nat) : compat b c = fits b c := by
  simp [compat,fits,bothEq,fastEq]

#print axioms fastEq


theorem enough {F A : List Nat} (h : Table F) (s : A ⊆ F) {i : Nat} (mi : i ∈ rows) :
    11 ≤ (avail A i).length := by
  rw [← h.full mi]
  apply sizeMono _ _ (h.unique.sublist List.filter_sublist)
  intro b mb
  obtain ⟨m,v⟩ := List.mem_filter.mp mb
  rw [avail,poolEq]
  refine List.mem_filter.mpr ⟨(start h).cover m,?_⟩
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨v,?_⟩
  by_cases mem : b ∈ A
  · simp [mem]
  apply (Bool.or_eq_true _ _).mpr;right
  apply List.all_eq_true.mpr;intro c mc
  rw [compatEq]
  exact (fitsEq _ _).mpr (h.fits _ m _ (s mc) (by intro eq;subst c;contradiction))

def secondStar : List Nat := [1017,1031,2055,3195,3461,3717,3845,3979,3987,4003,4035]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem secondCount : (avail secondStar 3).length = 4 := by decide +kernel

theorem secondImpossible {F : List Nat} (h : Table F) (s : secondStar ⊆ F) : False := by
  have t := enough h s (show 3 ∈ rows by decide)
  rw [secondCount] at t;omega

#print axioms secondImpossible
end PC90318.Graph.Local12.Fast
