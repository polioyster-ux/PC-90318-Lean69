import Closure

namespace PC90318.Graph
open Walsh
variable {α : Type} (G : Graph α) [DecidableEq α]

theorem overlapBound (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x b c : α} (mb : b ∈ G.family x) (mc : c ∈ G.family x)
    (size : G.deg x ≤ G.codeg x b + G.codeg x c) :
    0 < G.common (G.nbrs x) b c := by
  apply Nat.pos_of_ne_zero;intro zero
  have dis (i) (mi : i ∈ G.nbrs x) : ¬ (G.adj b i ∧ G.adj c i) := by
    rintro ⟨bi,ci⟩
    have p : 0 < G.common (G.nbrs x) b c :=
      (positiveBit _ (fun j => G.adj j b && G.adj j c)).mpr
        ⟨i,mi,by simp [G.rev bi,G.rev ci]⟩
    omega
  have ex (i) (mi : i ∈ G.nbrs x) : G.adj b i ∨ G.adj c i := by
    apply Classical.byContradiction;intro no
    let L := (G.nbrs x).filter (· != i)
    have h : G.codeg x b + G.codeg x c ≤ L.length := by
      rw [← G.hitsNbr,← G.hitsNbr,G.hitRow,G.hitRow,← total_add,
        splitPoint _ i (G.nbrUnique x) mi]
      simp only [not_or] at no
      simp only [Bool.not_eq_true] at no
      rw [no.1,no.2,Bool.toNat_false,Nat.zero_add]
      refine Nat.le_trans (sumLe _ _ (fun _ => 1) ?_) (by simp [constantSum,L])
      intro j mj
      have := dis j (List.mem_filter.mp mj).1
      cases p : G.adj b j <;> cases q : G.adj c j <;> simp [p,q] at this ⊢
    have l := removeLength _ i (G.nbrUnique x) mi
    unfold L at h;unfold deg at size;omega
  apply G.noComplement flat conn odd (x := x) (b := b) (c := c)
  refine ⟨mb,mc,?_⟩
  intro i mi
  have d := dis i mi
  have e := ex i mi
  cases p : G.adj b i <;> cases q : G.adj c i <;> simp [p,q] at d e ⊢

theorem overlapOdd (flat : G.Flat) {x b c : α}
    (mb : b ∈ G.family x) (mc : c ∈ G.family x) (ne : b ≠ c)
    (p : 0 < G.common (G.nbrs x) b c) :
    G.common (G.nbrs x) b c % 2 = 1 := by
  obtain ⟨i,mi,h⟩ := (positiveBit (G.nbrs x) (fun i => G.adj i b && G.adj i c)).mp p
  obtain ⟨ib,ic⟩ := (Bool.and_eq_true _ _).mp h
  have t := G.oddTriple flat i b c x ib ic (G.rev (G.memNbr.mp mi))
    ne (G.memFamily.mp mb).1.symm (G.memFamily.mp mc).1.symm
  unfold common
  rw [G.sumNbr x (fun y => G.adj y b && G.adj y c)]
  refine Eq.trans ?_ t
  unfold triple;congr 1;apply totalEq;intro y _
  rw [G.sym y b,G.sym y c,Bool.and_assoc]

theorem largeGap (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x b : α} (mb : b ∈ G.family x) (high : 4 ≤ G.deg x) :
    G.codeg x b + 4 ≤ G.deg x := by
  obtain ⟨bx,p⟩ := G.memFamily.mp mb
  rw [← G.hitsNbr] at p
  obtain ⟨i,mi,ib⟩ := G.hitsPos.mp p
  have reg := G.regular flat conn x i
  have lt := G.noTwins flat bx.symm (G.memNbr.mp mi) (G.rev ib) (by omega)
  have := G.degreeFour flat conn odd x
  have := flat.1 _ _ bx.symm
  by_cases h : G.codeg x b + 4 ≤ G.deg x
  · exact h
  let L := (G.nbrs x).filter (fun j => !G.adj b j)
  have len : L.length = 2 := by
    have s := splitFilter (G.nbrs x) (fun _ => true) (G.adj b)
    rw [List.filter_eq_self.mpr (show ∀ i ∈ G.nbrs x, true = true by simp)] at s
    simp at s
    have eq := G.suppLength x b
    unfold supp at eq;unfold deg at *;unfold L;change ((G.nbrs x).filter (fun i => G.adj b i)).length = _ at eq;omega
  have nd : L.Nodup := (G.nbrUnique x).sublist List.filter_sublist
  have pair : ∃ j ∈ L, ∃ k ∈ L, j ≠ k := by
    match L with
    | [] | [_] => simp at len
    | j :: k :: _ => exact ⟨j,by simp,k,by simp,fun e => (List.nodup_cons.mp nd).1 (by simp [e])⟩
  obtain ⟨j,mj,k,mk,jk⟩ := pair
  obtain ⟨nj,njb⟩ := List.mem_filter.mp mj
  obtain ⟨nk,nkb⟩ := List.mem_filter.mp mk
  obtain ⟨c,cx,jc,kc⟩ := G.another flat jk (G.rev (G.memNbr.mp nj)) (G.rev (G.memNbr.mp nk))
  have mc := G.inFamily cx (G.memNbr.mp nj) (G.rev jc)
  have bc : b ≠ c := by intro e;subst c;simp [G.rev jc] at njb
  have lo := G.positiveEven flat cx.symm (G.memNbr.mp nj) (G.rev jc)
  have t := G.overlapOdd flat mb mc bc (G.overlapBound flat conn odd mb mc (by omega))
  have both : ∀ y ∈ L, G.adj y c := by
    intro y my
    have sub : [j,k] ⊆ L := by
      intro z m;simp at m;rcases m with rfl|rfl <;> assumption
    have e := sizeEqSubset (A := [j,k]) (by simp [jk]) sub (by simp [len]) my
    simp at e;rcases e with rfl|rfl <;> assumption
  have split : G.common (G.nbrs x) b c + G.hits L c = G.codeg x c := by
    unfold common hits L
    rw [sumFiltered,← total_add,← G.hitsNbr]
    apply totalEq;intro y _
    rw [G.sym y b];cases G.adj b y <;> simp
  have full : G.hits L c = L.length := by
    unfold hits;rw [totalEq (g := fun _ => 1) (by
      intro y my;rw [both y my];rfl),constantSum,Nat.mul_one]
  have := flat.1 _ _ cx.symm;omega

#print axioms largeGap



def large (x : α) (k : Nat) := (G.family x).filter (fun b => decide (k ≤ G.codeg x b))

theorem largeCap (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x : α} (pos : 0 < G.deg x) {k : Nat} (high : G.deg x ≤ 2*k) :
    (G.large x k).length < G.deg x := by
  apply Nat.lt_of_not_ge;intro h
  let T := (G.large x k).take (G.deg x)
  have size : T.length = G.deg x := by simp [T,Nat.min_eq_left h]
  have sub : T ⊆ G.large x k := List.take_sublist _ _ |>.subset
  have nd : T.Nodup := ((G.familyND x).sublist List.filter_sublist).sublist (List.take_sublist _ _)
  have facts (b) (mb : b ∈ T) : b ∈ G.family x ∧ k ≤ G.codeg x b := by
    obtain ⟨m,t⟩ := List.mem_filter.mp (sub mb)
    exact ⟨m,of_decide_eq_true t⟩
  let I := G.nbrs x
  have gram (b) (mb : b ∈ T) (c) (mc : c ∈ T) :
      ip I (G.adj b) (G.adj c) = (decide (b ≠ c)).toNat := by
    obtain ⟨u,p⟩ := facts b mb
    obtain ⟨v,q⟩ := facts c mc
    by_cases ne : b = c
    · subst c;simp only [ip,I,Bool.and_self,ne_eq,not_true_eq_false,decide_false,Bool.toNat_false]
      rw [G.sumNbr x (G.adj b)]
      exact flat.1 _ _ (G.memFamily.mp u).1.symm
    have e := G.overlapOdd flat u v ne (G.overlapBound flat conn odd u v (by omega))
    simp only [ip,I,ne,ne_eq,not_false_eq_true,decide_true,Bool.toNat_true]
    refine Eq.trans ?_ e
    unfold common;congr 1;apply totalEq;intro i _
    rw [G.sym b i,G.sym c i]
  obtain ⟨a,ma⟩ := List.exists_mem_of_ne_nil I (List.length_pos_iff.mp pos)
  let U := fun b => plus (G.adj b) (mix G.adj T)
  let D := fun b j => U b j ^^ U b a
  have le : T.length ≤ (I.filter (· != a)).length := by
    apply dualBound _ _ nd D G.adj
    intro b mb c mc
    have z : ip I (fun _ => U b a) (G.adj c) = 0 := by
      cases U b a with
      | false => simp [ip,constantSum]
      | true =>
        simp only [ip,Bool.true_and,I]
        rw [G.sumNbr x (G.adj c)]
        exact flat.1 _ _ (G.memFamily.mp (facts c mc).1).1.symm
    have t : ip I (mix G.adj T) (G.adj c) = 1 := by
      rw [mixIP,splitPoint _ c nd mc,gram c mc c mc]
      rw [totalEq (L := T.filter (· != c)) (g := fun _ => 1) (by
        intro j mj
        obtain ⟨m,n⟩ := List.mem_filter.mp mj
        have ne : j ≠ c := by simpa using n
        simp [gram j m c mc,ne]),constantSum]
      have := removeLength _ c nd mc
      have := G.degreeFour flat conn odd x
      simp;omega
    have e : ip I (D b) (G.adj c) = ip (I.filter (· != a)) (D b) (G.adj c) := by
      unfold ip
      rw [splitPoint _ a (G.nbrUnique x) ma]
      simp [D,I]
    rw [← e]
    unfold D
    rw [ipAdd,z]
    unfold U plus
    rw [ipAdd,t,gram b mb c mc]
    by_cases eq : b = c <;> simp [eq]
  have l := removeLength I a (G.nbrUnique x) ma
  change T.length = I.length at size
  omega

#print axioms largeCap


theorem pairSmall (flat : G.Flat) {x b i j : α} (mb : b ∈ G.family x)
    (xi : G.adj x i) (xj : G.adj x j) (bi : G.adj b i) (bj : G.adj b j)
    (ij : i ≠ j) (two : G.codeg x b = 2) : G.codeg i j = 2 := by
  refine Nat.le_antisymm (G.atMostTwo (z := x) (w := b) ?_)
    (G.positiveEven flat ij (G.rev xi) (G.rev xj))
  intro t it jt
  by_cases tx : t = x
  · exact .inl tx
  by_cases tb : t = b
  · exact .inr tb
  have bx := (G.memFamily.mp mb).1
  have h := G.oddTriple flat i x t b (G.rev xi) it (G.rev bi) (Ne.symm tx) bx (Ne.symm tb)
  rw [G.triplePair two (G.rev xi) (G.rev bi) xj bj ij.symm,G.rev it,G.rev jt] at h
  contradiction

theorem heavyPair (flat : G.Flat) {x b i j : α} (mb : b ∈ G.family x)
    (xi : G.adj x i) (xj : G.adj x j) (bi : G.adj b i) (bj : G.adj b j)
    (ij : i ≠ j) (high : 4 ≤ G.codeg i j) : b ∈ G.large x 4 := by
  have ev := flat.1 _ _ (G.memFamily.mp mb).1.symm
  have p := (G.memFamily.mp mb).2
  have := G.pairSmall flat mb xi xj bi bj ij
  exact List.mem_filter.mpr ⟨mb,decide_eq_true (by omega)⟩

theorem fourthColumn (flat : G.Flat)
    {x i j : α} (xi : G.adj x i) (xj : G.adj x j) (ij : i ≠ j) (high : 4 ≤ G.codeg i j) :
    ∃ c ∈ G.large x 4, G.adj i c ∧ G.adj j c = false := by
  obtain ⟨b,bx,ib,jb⟩ := G.another flat ij (G.rev xi) (G.rev xj)
  have mb := G.inFamily bx xi (G.rev ib)
  have n := G.heavyPair flat mb xi xj (G.rev ib) (G.rev jb) ij high
  have l : 4 ≤ (G.supp x b).length := by
    rw [G.suppLength];exact of_decide_eq_true (List.mem_filter.mp n).2
  have ex : ∃ k ∈ G.supp x b, i ≠ k ∧ j ≠ k := by
    apply Classical.byContradiction;intro no
    have nd : (G.supp x b).Nodup := (G.nbrUnique x).sublist List.filter_sublist
    have t := sizeMono _ [i,j] nd (by
      intro k mk
      by_cases h : i = k
      · simp [h]
      by_cases q : j = k
      · simp [q]
      exact False.elim (no ⟨k,mk,h,q⟩))
    simp at t;omega
  obtain ⟨k,mk,ik,jk⟩ := ex
  obtain ⟨xk,bk⟩ := G.memSupp.mp mk
  have large : 4 ≤ G.codeg i k := by
    have := G.positiveEven flat ik (G.rev xi) (G.rev xk)
    have := flat.1 _ _ ik
    have rev : G.codeg b x = G.codeg x b := by
      unfold codeg;apply totalEq;intro s _;rw [Bool.and_comm]
    have := G.pairSmall flat (x := i) (b := k) (G.inFamily ik.symm (G.rev xi) (G.rev xk))
      ib (G.rev xi) (G.rev bk) (G.rev xk) bx
    rw [G.suppLength] at l;omega
  apply Classical.byContradiction;intro no
  have e : G.triple i j k = G.codeg i k := by
    unfold triple codeg;apply totalEq;intro c _
    cases ic : G.adj i c with
    | false => simp
    | true =>
      cases kc : G.adj k c with
      | false => simp
      | true =>
        cases jc : G.adj j c with
        | true => rfl
        | false =>
          have cx : c ≠ x := by intro h;subst c;rw [G.rev xj] at jc;contradiction
          exact False.elim (no ⟨c,G.heavyPair flat (G.inFamily cx xi (G.rev ic))
            xi xk (G.rev ic) (G.rev kc) ik large,ic,jc⟩)
  have h := G.oddTriple flat x j k i xj xk xi jk ij ik
  rw [e,flat.1 _ _ ik] at h;contradiction

#print axioms fourthColumn


theorem heavyCount (flat : G.Flat) {x i j : α}
    (xi : G.adj x i) (xj : G.adj x j) (ij : i ≠ j) (high : 4 ≤ G.codeg i j) :
    4 ≤ wt (G.large x 4) (G.adj i) := by
  obtain ⟨c,mc,ic,jc⟩ := G.fourthColumn flat xi xj ij high
  let L := (G.supp i j).filter (· != x)
  have nd : (G.supp i j).Nodup := (G.nbrUnique i).sublist List.filter_sublist
  have l := removeLength _ x nd (G.memSupp.mpr ⟨G.rev xi,G.rev xj⟩)
  rw [G.suppLength] at l
  have nc : c ∉ L := by
    intro m;have u := (G.memSupp.mp (List.mem_filter.mp m).1).2
    rw [jc] at u;contradiction
  have sub : (c :: L) ⊆ (G.large x 4).filter (G.adj i) := by
    intro b mb
    rcases List.mem_cons.mp mb with rfl|m
    · exact List.mem_filter.mpr ⟨mc,ic⟩
    obtain ⟨n,k⟩ := List.mem_filter.mp m
    obtain ⟨ib,jb⟩ := G.memSupp.mp n
    have bx : b ≠ x := by simpa using k
    exact List.mem_filter.mpr ⟨G.heavyPair flat (G.inFamily bx xi (G.rev ib))
      xi xj (G.rev ib) (G.rev jb) ij high,ib⟩
  have t := sizeMono _ _ (List.nodup_cons.mpr ⟨nc,nd.sublist List.filter_sublist⟩) sub
  rw [List.length_cons,filterSum _ (G.adj i)] at t
  unfold L at t;unfold wt;omega

theorem degreeNotEight (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (base : α) : G.deg base ≠ 8 := by
  intro eight
  obtain ⟨x,no⟩ := G.noThinVertex flat odd
  have r : G.deg x = 8 := (G.regular flat conn x base).trans eight
  have cap := G.largeCap flat conn odd (x := x) (k := 4) (by omega) (by omega)
  have low : total (G.nbrs x) (fun _ => 4) ≤
      total (G.nbrs x) (fun i => wt (G.large x 4) (G.adj i)) := by
    apply sumLe;intro i mi
    have xi := G.memNbr.mp mi
    apply Nat.le_of_not_gt;intro bad
    apply no i;refine ⟨xi,?_⟩
    intro j xj ij
    have := G.positiveEven flat ij (G.rev xi) (G.rev xj)
    have := flat.1 _ _ ij
    have := G.heavyCount flat xi xj ij
    omega
  unfold wt at low
  rw [constantSum,swapTotal (G.nbrs x) (G.large x 4) (fun i b => (G.adj i b).toNat)] at low
  have up : total (G.large x 4) (G.hits (G.nbrs x)) ≤ total (G.large x 4) (fun _ => 4) := by
    apply sumLe;intro b mb
    have m := (List.mem_filter.mp mb).1
    have := G.largeGap flat conn odd m (by omega)
    rw [G.hitsNbr];omega
  rw [constantSum] at up
  unfold hits at up;unfold deg at r cap;omega

theorem onlyTwelve (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (order : 3 < G.V.length) (small : G.V.length ≤ 61) (x : α) :
    G.deg x = 12 :=
  (G.remainingDegrees flat conn odd order small x).resolve_left (G.degreeNotEight flat conn odd x)

#print axioms degreeNotEight
#print axioms onlyTwelve
#check onlyTwelve
end PC90318.Graph

