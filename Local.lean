import Transport
namespace PC90318.Graph
open Walsh
variable {α : Type}

namespace Local12
variable (I B : List α) (M : α → α → Bool)
def size (b : α) := wt I (fun i => M i b)
def count (i j : α) := total B (fun b => (M i b && M j b).toNat)
def overlap (b c : α) := total I (fun i => (M i b && M i c).toNat)
def weight (i : α) := total I (fun j => 1 + count B M i j)
def special := total I (fun i => (decide (weight I B M i = 42)).toNat)
def inside (a b c : α) : Prop := ∀ i ∈ I, M i a → M i b ∨ M i c

structure Conditions : Prop where
  labels : I.Nodup
  columns : B.Nodup
  twelve : I.length = 12
  sizes : ∀ b ∈ B, size I M b ∈ [2,4,6,8]
  occurrences : ∀ i ∈ I, wt B (M i) = 11
  pairs : ∀ i ∈ I, ∀ j ∈ I, count B M i j % 2 = 1
  triples : ∀ i ∈ I, ∀ j ∈ I, ∀ k ∈ I, i ≠ j → i ≠ k → j ≠ k →
    total B (fun b => (M i b && M j b && M k b).toNat) % 2 = 0
  intersect : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → 0 < overlap I M b c → overlap I M b c % 2 = 1
  gap : ∀ b ∈ B, ∀ c ∈ B, size I M b + size I M c ≥ 12 → 0 < overlap I M b c
  forced : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → 0 < overlap I M b c →
    ∀ u ∈ B, ∀ v ∈ B, size I M u = 2 → size I M v = 2 →
    inside I M u b c → inside I M v b c → 0 < overlap I M u v
  nonminimal : ∀ i ∈ I, ¬ (∀ j ∈ I, i ≠ j → count B M i j = 1)

def Classification : Prop := ∀ (I B : List α) (M : α → α → Bool),
  Conditions I B M → special I B M % 2 = 1
end Local12

open Local12
variable (G : Graph α) [DecidableEq α]

omit [DecidableEq α] in
theorem localSize (x b : α) : size (G.nbrs x) G.adj b = G.codeg x b := G.hitsNbr x b

theorem localCount {x i j : α} (xi : G.adj x i) (xj : G.adj x j) :
    G.codeg i j = 1 + count (G.family x) G.adj i j := by
  unfold codeg;rw [G.familySplit xi (G.adj j),G.rev xj];rfl

theorem localSpecial (x : α) :
    special (G.nbrs x) (G.family x) G.adj = G.incidences 42 x := by
  apply totalEq;intro i mi
  have h : weight (G.nbrs x) (G.family x) G.adj i = G.score x i := by
    apply totalEq;intro j mj
    exact (G.localCount (G.memNbr.mp mi) (G.memNbr.mp mj)).symm
  rw [h]

omit [DecidableEq α] in
theorem localInside {x a b c : α} (h : inside (G.nbrs x) G.adj a b c) :
    G.supp x a ⊆ G.supp x b ++ G.supp x c := by
  intro i mi
  obtain ⟨xi,ai⟩ := G.memSupp.mp mi
  apply List.mem_append.mpr
  rcases h i (G.memNbr.mpr xi) (G.rev ai) with u|u
  · exact .inl (G.memSupp.mpr ⟨xi,G.rev u⟩)
  · exact .inr (G.memSupp.mpr ⟨xi,G.rev u⟩)



theorem localConditions (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x : α} (d : G.deg x = 12) (no : ∀ i, ¬ G.Thin x i) :
    Conditions (G.nbrs x) (G.family x) G.adj := by
  refine ⟨G.nbrUnique x,G.familyND x,d,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro b mb
    obtain ⟨ne,p⟩ := G.memFamily.mp mb
    have := flat.1 x b ne.symm
    have := G.largeGap flat conn odd mb (by omega)
    simp [G.localSize];omega
  · intro i mi
    have := G.familyRow (G.memNbr.mp mi)
    have := G.regular flat conn x i
    omega
  · intro i mi j mj
    exact (G.familyGram flat conn odd (G.memNbr.mp mi) j).trans (by rw [G.memNbr.mp mj];rfl)
  · intro i mi j mj k mk ij ik jk
    have xi := G.memNbr.mp mi
    have xj := G.memNbr.mp mj
    have xk := G.memNbr.mp mk
    have h := G.oddTriple flat x j k i xj xk xi jk ij ik
    unfold triple at h
    simp only [Bool.and_assoc] at h ⊢
    rw [G.familySplit xi (fun b => G.adj j b && G.adj k b),G.rev xj,G.rev xk] at h
    simp only [Bool.true_and,Bool.toNat_true] at h
    omega
  · intro b mb c mc ne p
    exact G.overlapOdd flat mb mc ne p
  · intro b mb c mc high
    rw [G.localSize,G.localSize] at high
    exact G.overlapBound flat conn odd mb mc (by omega)
  · intro b mb c mc ne p u mu v mv tu tv su sv
    rw [G.localSize] at tu tv
    exact G.noDisjointPairs flat mb mc ne p mu mv tu tv (G.localInside su) (G.localInside sv)
  · intro i mi thin
    have xi := G.memNbr.mp mi
    apply no i;refine ⟨xi,?_⟩
    intro j xj ij
    rw [G.localCount xi xj,thin j (G.memNbr.mpr xj) ij]

theorem boundOfClassification (cert : Classification (α := α))
    (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (order : 3 < G.V.length) : 63 ≤ G.V.length := by
  apply Nat.le_of_not_gt;intro small
  obtain ⟨x,d,no,h⟩ := G.residualTwelve flat conn odd order (by omega)
  have t := cert _ _ _ (G.localConditions flat conn odd d no)
  rw [G.localSpecial,h] at t;contradiction

#print axioms localConditions
#print axioms boundOfClassification
#check boundOfClassification
end PC90318.Graph
