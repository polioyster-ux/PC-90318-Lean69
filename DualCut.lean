import Seven
import Rank85
namespace PC90318.Graph
open Walsh
variable {α : Type} (G : Graph α) [DecidableEq α]

theorem oppositeLe (flat : G.Flat) {x a v j : α} (ha : G.adj x a)
    (mv : v ∈ G.block x a) (xj : G.adj x j) (jv : G.adj j v) :
    (G.block x j).length ≤ (G.block x a).length := by
  let B := G.block x j
  let R := G.block x a
  have mj := G.selfLink flat x j xj
  have nd : B.Nodup := (G.nbrUnique x).sublist List.filter_sublist
  have gram (i) (mi : i ∈ B) (k) (mk : k ∈ B) :
      ip R (G.adj i) (G.adj k) = (decide (i ≠ k)).toNat := by
    have xi := G.memNbr.mp (List.mem_filter.mp mi).1
    have xk := G.memNbr.mp (List.mem_filter.mp mk).1
    have ex : ∃ y ∈ R, G.adj y i := by
      by_cases h : i = j
      · subst i; exact ⟨v,mv,G.rev jv⟩
      obtain ⟨y,xy,yi,yj⟩ := (G.twoCols flat xj mi mj h).1
      have xv := G.memNbr.mp (List.mem_filter.mp mv).1
      exact ⟨y,List.mem_filter.mpr ⟨G.memNbr.mpr xy,
        (G.sameColumn flat ha xy xv xj yj (G.rev jv)).trans (List.mem_filter.mp mv).2⟩,yi⟩
    obtain ⟨y,my,yi⟩ := ex
    change i ∈ G.block x j at mi
    have t := G.linkClass flat xj xk xi mk
    rw [G.testIP x i k xk] at t
    unfold ip R
    rw [G.innerRestrict flat ha my xi yi]
    by_cases h : i = k
    · subst k;simp [mi,ip] at t ⊢;omega
    simp [mi,h,Ne.symm h,ip] at t ⊢
    omega
  have le : (B.filter (· != j)).length ≤ R.length := by
    apply dualBound _ _ (nd.sublist List.filter_sublist)
      (fun i y => G.adj i y ^^ G.adj j y) G.adj
    intro i mi k mk
    obtain ⟨m,h⟩ := List.mem_filter.mp mk
    simp at h
    rw [ipAdd,gram i (List.mem_filter.mp mi).1 k m,gram j mj k m]
    by_cases q : i = k <;> simp [Ne.symm h,q]
  have := removeLength B j nd mj
  have := G.blockOdd flat x j xj
  have := G.blockOdd flat x a ha
  unfold B R at *;omega

theorem oppositeSize (flat : G.Flat) {x a v j : α} (ha : G.adj x a)
    (mv : v ∈ G.block x a) (xj : G.adj x j) (jv : G.adj j v) :
    (G.block x j).length = (G.block x a).length := by
  apply Nat.le_antisymm (G.oppositeLe flat ha mv xj jv)
  have h := G.oppositeLe flat xj (G.selfLink flat x j xj)
    (G.memNbr.mp (List.mem_filter.mp mv).1) (G.rev jv)
  rwa [G.sameBlock flat ha mv] at h

theorem pairSum (flat : G.Flat) {x a v w j : α} (ha : G.adj x a)
    (mv : v ∈ G.block x a) (mw : w ∈ G.block x a) (ne : v ≠ w)
    (xj : G.adj x j) (jv : G.adj j v) (jw : G.adj j w) (two : G.codeg x j = 2) :
    G.codeg x v + G.codeg x w ≤ (G.block x a).length + 1 := by
  have xv := G.memNbr.mp (List.mem_filter.mp mv).1
  have xw := G.memNbr.mp (List.mem_filter.mp mw).1
  have jx : j ≠ x := by intro e;subst j;rw [G.loopless] at xj;contradiction
  have vw := G.pairSmall flat (G.inFamily jx xv jv) xv xw jv jw ne two
  let B := G.block x j
  have nd : B.Nodup := (G.nbrUnique x).sublist List.filter_sublist
  have mj := G.selfLink flat x j xj
  have col (i) (xi : G.adj x i) (ji : G.adj j i) :
      total B (fun z => (G.adj i z).toNat) = G.codeg x i := by
    have h := G.innerRestrict flat xj mj xi ji (fun _ => true)
    simp only [Bool.and_true] at h
    rw [h,G.sumNbr];rfl
  have cap : total B (fun z => (G.adj v z && G.adj w z).toNat) ≤ 1 := by
    have h := countOne B nd j
    have m : j ∈ B := mj
    simp [m] at h
    rw [← h]
    apply sumLe;intro z mz
    have xz := G.memNbr.mp (List.mem_filter.mp mz).1
    have zx : z ≠ x := by intro e;subst z;rw [G.loopless] at xz;contradiction
    cases t : G.adj v z <;> cases u : G.adj w z <;> try simp
    have eq := (G.uniqueOther vw (G.rev xv) (G.rev xw) (G.rev jv) (G.rev jw) jx t u).resolve_left zx
    simp [eq]
  have h := pigeon B (G.adj v) (G.adj w)
  rw [col v xv jv,col w xw jw] at h
  have eq : B.length = (G.block x a).length := G.oppositeSize flat ha mv xj jv
  omega
theorem sharpPairWidth (flat : G.Flat) (conn : G.Connected) {x a v w j : α} (ha : G.adj x a)
    (mv : v ∈ G.block x a) (mw : w ∈ G.block x a) (ne : v ≠ w)
    (xj : G.adj x j) (jv : G.adj j v) (jw : G.adj j w) (two : G.codeg x j = 2) :
    (G.missed x (G.block x a)).length + 2 * G.deg x ≤
      (G.exterior x).length + (G.block x a).length + 3 := by
  have xv := G.memNbr.mp (List.mem_filter.mp mv).1
  have xw := G.memNbr.mp (List.mem_filter.mp mw).1

  have jx : j ≠ x := by intro e;subst j;rw [G.loopless] at xj;contradiction
  have vw := G.pairSmall flat (G.inFamily jx xv jv) xv xw jv jw ne two
  let R := G.block x a
  have bound : (G.missed x R).length +
      (total (G.exterior x) (fun b => (G.adj v b).toNat) +
       total (G.exterior x) (fun b => (G.adj w b).toNat)) ≤ (G.exterior x).length := by
    unfold missed
    rw [filterSum,← total_add,← total_add]
    refine Nat.le_trans (sumLe _ _ (fun _ => 1) ?_) (by simp [constantSum])
    intro b mb
    have e := G.memExt.mp mb
    have no : ¬ (G.adj v b ∧ G.adj w b) := by
      rintro ⟨vb,wb⟩
      have t := G.uniqueOther vw (G.rev xv) (G.rev xw) (G.rev jv) (G.rev jw) jx vb wb
      rcases t with h|h
      · exact e.1 h
      · subst b;rw [e.2.1] at xj;contradiction
    by_cases zero : G.hits R b = 0
    · have off (i) (mi : i ∈ R) : G.adj i b = false := by
        apply Bool.eq_false_iff.mpr;intro k
        have p : 0 < G.hits R b := G.hitsPos.mpr ⟨i,mi,k⟩
        omega
      simp [zero,off v mv,off w mw]
    · cases p : G.adj v b <;> cases q : G.adj w b <;> simp [zero,p,q] at no ⊢

  have t := G.pairSum flat ha mv mw ne xj jv jw two
  have p := G.outerCount xv
  have q := G.outerCount xw
  rw [← G.regular flat conn x v] at p
  rw [← G.regular flat conn x w] at q
  unfold R at *;omega

theorem sharpWidth (flat : G.Flat) (conn : G.Connected) {x a : α}
    (ha : G.adj x a) (act : 0 < G.codeg x a) (s k : Nat)
    (size : (G.block x a).length = s) (sk : s = k + 4) :
    let m := (G.missed x (G.block x a)).length
    let d := (G.exterior x).length
    m + 2 * G.deg x ≤ d + s + 3 ∨ k * m + s * (G.deg x - s) ≤ k * d := by
  let R := G.block x a
  by_cases e : ∃ b ∈ G.exterior x, G.hits R b + 2 = s
  · obtain ⟨b,mb,l⟩ := e
    unfold R at l
    obtain ⟨v,mv,w,mw,ne,j,xj,jv,jw,t⟩ := G.omittedPair flat ha (G.memExt.mp mb) (by omega)
    left;rw [← size];exact G.sharpPairWidth flat conn ha mv mw ne xj jv jw t
  right
  have bound : k * (G.missed x R).length + total (G.exterior x) (G.hits R) ≤
      k * (G.exterior x).length := by
    unfold missed;rw [filterSum,← timesSum,← total_add]
    refine Nat.le_trans (sumLe _ _ (fun _ => k) ?_) (by simp [constantSum,Nat.mul_comm])
    intro b mb
    by_cases zero : G.hits R b = 0
    · simp [zero]
    have p := G.partialHit flat ha act (G.memExt.mp mb)
    have t := G.oddHit flat ha (G.memExt.mp mb) (Nat.pos_of_ne_zero zero)
    have u : G.hits R b + 2 ≠ s := fun h => e ⟨b,mb,h⟩
    have := G.blockOdd flat x a ha
    simp [zero];unfold R at *;omega
  have t := G.touchBound flat conn ha
  dsimp only at t;rw [size] at t
  simp only [Nat.mul_sub]
  unfold R at *;omega
#print axioms sharpWidth

theorem highDegree83 (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (base : α) (high : 28 ≤ G.deg base) : 83 ≤ G.V.length := by
  apply Nat.le_of_not_gt;intro low
  obtain ⟨x,L,c,even,sizes,_⟩ := G.blockSelection flat odd
  have reg := G.regular flat conn base x
  have mult := G.degreeFour flat conn odd x
  have dist := G.distanceBound x
  have rank := G.rankLower flat c
  have cap := G.adjacencyRank85 flat conn odd (by omega)
  have f := G.fourBlocks flat conn odd (by omega) c
  have tl : L.flatten.length ≤ G.deg x := by rw [c.2.2];exact List.length_filter_le _ _
  have nz : 2 ≤ L.length := by
    by_cases h : L = []
    · simp [h] at rank;omega
    have := mt List.length_eq_zero_iff.mp h
    omega
  have four : 4 ≤ L.length := by
    by_cases h : L.length = 2
    · match L with
      | [] | [_] | _::_::_::_ => simp at h
      | [S,T] =>
        have := G.twoBlockDistance flat conn odd (by omega) c
        omega
    omega
  obtain ⟨R,m,least⟩ := leastBlock L (by omega)
  have nd := G.activeDistinct flat c
  have l : 0 < (L.erase R).length := by rw [List.length_erase_of_mem m];omega
  obtain ⟨T,mt⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp l)
  have ne : R ≠ T := by intro e;subst T;exact nd.not_mem_erase mt
  have sz := sizes R m
  have est := sizeEstimates L R.length (fun b mb => ⟨(sizes b mb).1,least b mb⟩)
  have le := Nat.mul_le_mul_left R.length four
  obtain ⟨a,ma,act,rfl⟩ := c.1 R m
  obtain ⟨b,mb,actB,rfl⟩ := c.1 T (List.erase_subset mt)
  have ha := G.memNbr.mp ma
  have miss := G.missingCount flat conn odd ha (G.memNbr.mp mb) actB ne c
  have three := G.threeBound flat conn ha act
  have five := G.fiveBound flat conn ha (by omega) act
  have seven := G.sharpWidth flat conn ha act 7 3
  have split := G.splitMiss flat ha (fun _ => 1)
  simp only [constantSum,Nat.mul_one] at split
  have res := G.width flat conn odd (G.blockCut flat ha)
  have nine := G.sharpWidth flat conn ha act 9 5
  omega

#print axioms highDegree83
end PC90318.Graph

