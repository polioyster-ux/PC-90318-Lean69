import SixPartition
namespace PC90318.Graph
open Walsh Local12 SixMasks
open Local12.Fast
variable {α : Type} {G : Graph α} [DecidableEq α] {x a b : α} {U V W Q : List α}
set_option linter.unusedSectionVars false

def code6 (G : Graph α) (x c : α) := pack G.adj c (G.inactive x)
def at6 (G : Graph α) (x : α) (j : Nat) := (G.inactive x).getD j x
def word6 (G : Graph α) (x : α) (U : List α) := U.map (G.code6 x)
def sorted6 (L : List Nat) := L.mergeSort (fun a b => decide (a ≤ b))

theorem allLabel {i} (m : i ∈ labels) : ∃ j, j < 6 ∧ i = 2^j := by
  rw [show labels = (List.range 6).map (fun j => 2^j) by decide] at m
  obtain ⟨j,h,rfl⟩ := List.mem_map.mp m
  exact ⟨j,List.mem_range.mp h,rfl⟩

theorem atBit (z j : Nat) : ((z &&& (2^j)) != 0) = bit j z := by
  cases h : bit j z with
  | false =>
    have t : z &&& 2^j = 0 := by
      apply Nat.eq_of_testBit_eq;intro i
      by_cases e : j = i
      · subst i;unfold bit at h;simp [Nat.testBit_and,Nat.testBit_two_pow,h]
      simp [Nat.testBit_and,Nat.testBit_two_pow,e]
    simp [t]
  | true =>
    have t : z &&& 2^j ≠ 0 := by
      intro q;have := congrArg (fun n : Nat => n.testBit j) q
      unfold bit at h;simp [Nat.testBit_and,Nat.testBit_two_pow,h] at this
    simp [t]

theorem xorBit (L : List Nat) (i : Nat) :
    (bit i (xorAll L)).toNat = total L (fun z => (bit i z).toNat) % 2 := by
  have aux (A : List Nat) (n : Nat) :
      (bit i (A.foldl (· ^^^ ·) n)).toNat = ((bit i n).toNat + total A (fun z => (bit i z).toNat)) % 2 := by
    induction A generalizing n with
    | nil => simp [total];cases bit i n <;> rfl
    | cons z A ih =>
      rw [List.foldl_cons,ih]
      change _ = ((bit i n).toNat + ((bit i z).toNat + total A _)) % 2
      unfold bit;rw [Nat.testBit_xor]
      cases Nat.testBit n i <;> cases Nat.testBit z i <;> simp <;> omega
  simpa [bit,xorAll] using aux L 0

theorem sixZ : ∀ i : Fin 64, six i.val = 0 ↔ i.val = 0 := by decide +kernel
theorem sixSum (z : Nat) : six z = total (List.range 6) (fun j => (bit j z).toNat) := by
  rw [sixEq,show List.range 6 = [0,1,2,3,4,5] by decide]
  simp [lowBits,total,Nat.add_assoc]

namespace Ten
variable (p : G.Ten x a b)
include p
theorem smallCode (c) : G.code6 x c < 64 := by
  have t := packBound G.adj c (G.inactive x);rw [p.six] at t;exact t
theorem atMap : (List.range 6).map (G.at6 x) = G.inactive x := by
  simpa [p.six,at6] using unpack x (G.inactive x)
theorem atMem {j : Nat} (h : j < 6) : G.at6 x j ∈ G.inactive x := by
  rw [← p.atMap];exact List.mem_map.mpr ⟨j,List.mem_range.mpr h,rfl⟩
theorem atInj {i j : Nat} (h : i < 6) (k : j < 6) : G.at6 x i = G.at6 x j ↔ i = j := by
  have nd : ((List.range 6).map (G.at6 x)).Nodup := by rw [p.atMap];exact (G.nbrUnique x).sublist List.filter_sublist
  rw [List.Nodup,List.pairwise_map] at nd
  have t {u v} (l : u < 6) (m : v < 6) (e : u < v) : G.at6 x u ≠ G.at6 x v := by
    have aux (L : List Nat) (n : L.Pairwise (fun i j => G.at6 x i ≠ G.at6 x j))
        (a : u ∈ L) (b : v ∈ L) : G.at6 x u ≠ G.at6 x v := by
      induction L with
      | nil => simp at a
      | cons j L ih =>
        obtain ⟨f,g⟩ := List.pairwise_cons.mp n
        rcases List.mem_cons.mp a with rfl|ma
        · exact f v ((List.mem_cons.mp b).resolve_left (by omega))
        rcases List.mem_cons.mp b with rfl|mb
        · exact Ne.symm (f u ma)
        exact ih g ma mb
    exact aux _ nd (List.mem_range.mpr l) (List.mem_range.mpr m)
  constructor
  · intro e;apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun z => t k h z e.symm)
    exact Nat.le_of_not_gt (fun z => t h k z e)
  intro e;rw [e]

theorem codeBit {i} (h : i < 6) (c) : bit i (G.code6 x c) = G.adj (G.at6 x i) c :=
  packBit G.adj c x _ (by rw [p.six];exact h)

theorem codeCommon (c d) : Fast.six (G.code6 x c &&& G.code6 x d) = G.common (G.inactive x) c d := by
  rw [sixSum,common,← p.atMap,mapTotal];apply totalEq;intro i mi
  have l := List.mem_range.mp mi
  rw [show bit i (G.code6 x c &&& G.code6 x d) = (bit i (G.code6 x c) && bit i (G.code6 x d)) from Nat.testBit_and _ _ _,
    p.codeBit l,p.codeBit l]
theorem codeHits (c) : Fast.six (G.code6 x c) = G.hits (G.inactive x) c := by
  simpa [hits,common] using p.codeCommon c c
theorem codeRow {i} (h : i < 6) (L) :
    row (G.word6 x L) (2^i) = G.word6 x (L.filter (G.adj (G.at6 x i))) := by
  unfold row word6;rw [List.filter_map];congr 1;apply List.filter_congr;intro c _;simp [atBit,p.codeBit h]




theorem xorEq {L : List α} {A : List Nat} (perm : A.Perm (G.word6 x L))
    {z : Nat} (smallZ : z < 64)
    (value : ∀ i, i < 6 → total L (fun c => (G.adj (G.at6 x i) c).toNat) % 2 = (bit i z).toNat) :
    xorAll A = z := by
  apply Nat.eq_of_testBit_eq;intro i
  have t := xorBit A i;rw [permTotal perm,word6,mapTotal] at t
  by_cases h : i < 6
  · rw [totalEq (g := fun c => (G.adj (G.at6 x i) c).toNat) (by intro c _;rw [p.codeBit h]),value i h] at t
    unfold bit at t;cases h1 : (xorAll A).testBit i <;> cases h2 : z.testBit i <;> simp [h1,h2] at t ⊢
  · have l : 64 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ i by omega)
    rw [totalEq (g := fun _ => 0) (by
      intro c _;simp [bit,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (p.smallCode c) l)]),constantSum] at t
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le smallZ l)]
    simpa [bit] using t
  all_goals first | done | (unfold bit at t;cases h1 : (xorAll A).testBit i <;> cases h2 : z.testBit i <;> simp [h1,h2] at t ⊢)

theorem rowXor {s} (g : Group6 G x a b U s) {A} (perm : List.Perm A (G.word6 x U)) :
    xorAll A = 63 := by
  apply p.xorEq perm (by decide);intro i h
  rw [g.rows _ (p.atMem h)]
  exact (show ∀ i : Fin 6, 1 = (bit i.val 63).toNat by decide) ⟨i,h⟩

theorem colGram (r : Parts6 G x a b U V W Q) {D} (perm : List.Perm D (G.word6 x (U++V++W++Q))) :
    SixMasks.gram D := by
  rw [SixMasks.gram,List.all_eq_true];intro z m
  obtain ⟨j,h,rfl⟩ := allLabel m
  have q := perm.filter (fun z => (z &&& (2^j)) != 0)
  change List.Perm (row D (2^j)) (row _ (2^j)) at q
  rw [p.codeRow h] at q
  apply beq_iff_eq.mpr;apply p.xorEq q
  · exact (show ∀ i : Fin 6, 63 ^^^ 2^i.val < 64 by decide) ⟨j,h⟩
  intro i l
  rw [crossFilter _ _ (G.adj (G.at6 x i)),totalAppend,totalAppend,totalAppend,← r.split]
  have e := p.gram (p.atMem h) (p.atMem l)
  have f : bit i 63 = true := (show ∀ i : Fin 6, bit i.val 63 = true by decide) ⟨i,l⟩
  change ip _ _ _ = _
  rw [e];unfold bit at *;rw [Nat.testBit_xor,f,Nat.testBit_two_pow]
  by_cases k : i = j <;> simp [p.atInj l h,k] <;> simp_all only [eq_comm] <;> decide
end Ten
end PC90318.Graph


