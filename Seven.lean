import Rank77
namespace PC90318.Graph
open Walsh
variable {α : Type} (G : Graph α) [DecidableEq α]

theorem omittedPair (flat : G.Flat) {x a b : α} (ha : G.adj x a) (eb : G.ext x b)
    (gap : G.hits (G.block x a) b + 2 = (G.block x a).length) :
    ∃ v ∈ G.block x a, ∃ w ∈ G.block x a, v ≠ w ∧
      ∃ j, G.adj x j ∧ G.adj j v ∧ G.adj j w ∧ G.codeg x j = 2 := by
  let R := G.block x a
  let M := R.filter (fun y => !G.adj b y)
  have l : M.length = 2 := by
    have e := splitFilter R (fun _ => true) (G.adj b)
    simp only [Bool.true_and] at e
    have all : (R.filter (fun _ => true)).length = R.length := by rw [filterSum];simp [constantSum]
    rw [all] at e
    rw [G.hitRow,← filterSum] at gap
    exact Nat.add_left_cancel (e.trans gap.symm)
  have nd : M.Nodup := (G.nbrUnique x).sublist (List.filter_sublist.trans List.filter_sublist)
  obtain ⟨v,w,eq⟩ : ∃ v w, M = [v,w] := by
    revert l;generalize M = L
    match L with
    | [] | [_] | _::_::_::_ => simp
    | [v,w] => exact fun _ => ⟨v,w,rfl⟩
  have mv : v ∈ R := (List.mem_filter.mp (show v ∈ M by simp [eq])).1
  have mw : w ∈ R := (List.mem_filter.mp (show w ∈ M by simp [eq])).1
  have ne : v ≠ w := by simpa [eq] using nd
  obtain ⟨j,xj,jv,jw⟩ := (G.twoCols flat ha mv mw ne).1
  refine ⟨v,mv,w,mw,ne,j,xj,jv,jw,?_⟩
  have u : G.hits R j = G.codeg x j := by
    rw [G.hitRow,← G.hitsNbr,G.hitRow]
    simpa using G.innerRestrict flat ha mv xj (G.rev jv) (fun _ => true)
  have jb : j ≠ b := by intro e;subst j;rw [eb.2.1] at xj;contradiction
  have h := G.innerOverlap flat ha xj eb.1 jb
  have even : G.hits R j % 2 = 0 := G.blockZero flat ha j (G.memNbr.mpr xj)
  have parts := splitFilter R (G.adj j) (G.adj b)
  have e : (R.filter (fun i => G.adj j i && !G.adj b i)).length = 2 := by
    rw [show R.filter (fun i => G.adj j i && !G.adj b i) = M.filter (G.adj j) by
      unfold M;rw [List.filter_filter]]
    simp [eq,jv,jw]
  rw [e,filterSum,filterSum] at parts
  rw [← u,G.hitRow];rw [G.hitRow] at even
  unfold R at *;omega

theorem pairWidth (flat : G.Flat) (conn : G.Connected) {x a v w j : α} (ha : G.adj x a)
    (mv : v ∈ G.block x a) (mw : w ∈ G.block x a) (ne : v ≠ w)
    (xj : G.adj x j) (jv : G.adj j v) (jw : G.adj j w) (two : G.codeg x j = 2) :
    (G.missed x (G.block x a)).length + 2 * G.deg x ≤
      (G.exterior x).length + 2 * (G.block x a).length := by
  have xv := G.memNbr.mp (List.mem_filter.mp mv).1
  have xw := G.memNbr.mp (List.mem_filter.mp mw).1

  have jx : j ≠ x := by intro e;subst j;rw [G.loopless] at xj;contradiction
  have vw := G.pairSmall flat (G.inFamily jx xv jv) xv xw jv jw ne two
  let R := G.block x a
  have lower (y) (my : y ∈ R) :
      G.deg x ≤ R.length + total (G.exterior x) (fun b => (G.adj y b).toNat) := by
    rw [G.regular flat conn x y,G.outerCount (G.memNbr.mp (List.mem_filter.mp my).1)]
    exact Nat.add_le_add_right (G.innerBound flat ha my) _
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
  have := lower v mv
  have := lower w mw
  unfold R at *;omega

theorem sevenWidth (flat : G.Flat) (conn : G.Connected) {x a : α}
    (ha : G.adj x a) (act : 0 < G.codeg x a) (size : (G.block x a).length = 7) :
    (G.missed x (G.block x a)).length + 2 * G.deg x ≤ (G.exterior x).length + 14 := by
  let R := G.block x a
  by_cases e : ∃ b ∈ G.exterior x, G.hits R b = 5
  · obtain ⟨b,mb,l⟩ := e
    unfold R at l
    obtain ⟨v,mv,w,mw,ne,j,xj,jv,jw,t⟩ := G.omittedPair flat ha (G.memExt.mp mb) (by omega)
    have := G.pairWidth flat conn ha mv mw ne xj jv jw t
    omega
  have bound : 3 * (G.missed x R).length + total (G.exterior x) (G.hits R) ≤
      3 * (G.exterior x).length := by
    unfold missed;rw [filterSum,← timesSum,← total_add]
    refine Nat.le_trans (sumLe _ _ (fun _ => 3) ?_) (by simp [constantSum,Nat.mul_comm])
    intro b mb
    by_cases zero : G.hits R b = 0
    · simp [zero]
    have p := G.partialHit flat ha act (G.memExt.mp mb)
    have t := G.oddHit flat ha (G.memExt.mp mb) (Nat.pos_of_ne_zero zero)
    have u : G.hits R b ≠ 5 := fun h => e ⟨b,mb,h⟩
    simp [zero];unfold R at *;omega
  have t := G.touchBound flat conn ha
  dsimp only at t;rw [size] at t
  have l : (G.missed x R).length ≤ (G.exterior x).length := List.length_filter_le _ _
  unfold R at *;omega

#print axioms sevenWidth

theorem highDegree75 (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (base : α) (high : 24 ≤ G.deg base) : 75 ≤ G.V.length := by
  apply Nat.le_of_not_gt;intro low
  obtain ⟨x,L,c,even,sizes,_⟩ := G.blockSelection flat odd
  have reg := G.regular flat conn base x
  have mult := G.degreeFour flat conn odd x
  have dist := G.distanceBound x
  have rank := G.rankLower flat c
  have cap := G.adjacencyRank77 flat conn odd (by omega)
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
  have seven := G.sevenWidth flat conn ha act
  omega

#print axioms highDegree75
#check highDegree75
end PC90318.Graph
