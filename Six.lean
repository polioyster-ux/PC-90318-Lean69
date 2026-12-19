import Four

namespace PC90318.Graph
open Walsh
variable {α : Type} (G : Graph α) [DecidableEq α]

-- Columns missing A but meeting B.
def side (x a b : α) := (G.missed x (G.block x a)).filter (mix G.adj (G.block x b))

theorem sideFacts (flat : G.Flat) {x a b c : α} (P : G.Profile x a b)
    (mc : c ∈ G.side x a b) :
    G.ext x c ∧ G.hits (G.block x a) c = 0 ∧ G.hits (G.block x b) c % 2 = 1 ∧
    G.hits (G.inactive x) c % 2 = 1 := by
  obtain ⟨m,h⟩ := List.mem_filter.mp mc
  obtain ⟨ec,z⟩ := List.mem_filter.mp m
  have e := G.memExt.mp ec
  have t := of_decide_eq_true z
  have u : G.hits (G.block x b) c % 2 = 1 := by unfold hits;rw [← mixEval,h];rfl
  have := G.loadSum P c
  have := flat.1 x c e.1.symm
  exact ⟨e,t,u,by omega⟩

theorem sideDegree (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b i : α} (P : G.Profile x a b) (mi : i ∈ G.inactive x) :
    3 ≤ total (G.side x a b) (fun c => (G.adj i c).toNat) := by
  let D := (G.side x a b).filter (G.adj i)
  have both (y) (my : y ∈ G.block x b) :
      total D (fun c => (G.adj y c).toNat) % 2 = 1 := by
    have xi := G.memNbr.mp (List.mem_filter.mp mi).1
    have xy := G.memNbr.mp (List.mem_filter.mp my).1
    have ny : y ∉ G.block x a :=
      fun h => P.ne ((G.sameBlock flat P.ha h).symm.trans (G.sameBlock flat P.hb my))
    have no := G.inactiveMissing P mi
    have h := G.missedGram flat conn odd P.ha xi xy no.1 ny
    rw [G.inactiveBlock flat mi] at h
    have ne : y ≠ i := by intro e;subst y;exact no.2 my
    simp only [List.mem_singleton,ne,not_false_eq_true,decide_true,Bool.toNat_true,ip] at h
    unfold D side
    rw [crossFilter _ _ (G.adj y),sumFiltered]
    refine Eq.trans ?_ h
    congr 1;apply totalEq;intro c mc
    cases t : G.adj y c with
    | false => simp
    | true => rw [if_pos (G.inBit flat P.hb my (G.memExt.mp (List.mem_filter.mp mc).1) t)]
  have parity : D.length % 2 = 1 := by
    have q := modEq (L := G.block x b)
      (f := fun y => total D (fun c => (G.adj y c).toNat))
      (g := fun _ => 1) both
    rw [swapTotal (G.block x b) D (fun y c => (G.adj y c).toNat),constantSum,
      Nat.mul_one,G.blockOdd flat x b P.hb] at q
    have t := modEq (L := D) (f := G.hits (G.block x b)) (g := fun _ => 1)
      (fun c mc => (G.sideFacts flat P (List.mem_filter.mp mc).1).2.2.1)
    rw [constantSum,Nat.mul_one] at t
    exact t.symm.trans q
  have notOne : D.length ≠ 1 := by
    intro h
    obtain ⟨c,eq⟩ := List.length_eq_one_iff.mp h
    have mc : c ∈ D := by rw [eq];simp
    obtain ⟨y,my,no⟩ := G.absentLabel flat P.hb P.actB
      (G.sideFacts flat P (List.mem_filter.mp mc).1).1
    have := both y my
    simp [eq,total,no] at this
  rw [← filterSum]
  change 3 ≤ D.length
  omega

theorem tripleSide (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b : α} (P : G.Profile x a b) :
    ∃ c ∈ G.side x a b, G.hits (G.inactive x) c = 3 := by
  obtain ⟨_,_,four,_,cap,_⟩ := G.onlySix flat conn odd P
  apply Classical.byContradiction;intro no
  have e : total (G.side x a b) (G.hits (G.inactive x)) =
      total (G.side x a b) (fun _ => 1) := by
    apply totalEq;intro c mc
    have := (G.sideFacts flat P mc).2.2.2
    have := G.hitLe (G.inactive x) c
    have ne : G.hits (G.inactive x) c ≠ 3 := fun h => no ⟨c,mc,h⟩
    omega
  have h := sumLe (G.inactive x) (fun _ => 3)
    (fun i => total (G.side x a b) (fun c => (G.adj i c).toNat))
    (fun i mi => G.sideDegree flat conn odd P mi)
  rw [constantSum,swapTotal (G.inactive x) (G.side x a b) (fun i c => (G.adj i c).toNat)] at h
  have l : (G.side x a b).length ≤ (G.missed x (G.block x a)).length :=
    List.length_filter_le _ _
  rw [constantSum] at e
  unfold hits at e;omega

#print axioms tripleSide

def common (R : List α) (c d : α) := total R (fun i => (G.adj i c && G.adj i d).toNat)

omit [DecidableEq α] in
theorem commonSym (R : List α) (c d : α) : G.common R c d = G.common R d c := by
  apply totalEq;intro i _;rw [Bool.and_comm]

omit [DecidableEq α] in
theorem commonZero {R : List α} {c : α} (z : G.hits R c = 0) (d : α) :
    G.common R c d = 0 := by
  have t := inclCount R (fun i => G.adj i d) (fun i => G.adj i c)
  rw [G.commonSym];exact Nat.eq_zero_of_le_zero (Nat.le_trans t (Nat.le_of_eq z))

omit [DecidableEq α] in
theorem commonAll {R : List α} {c : α} (h : ∀ i ∈ R, G.adj i c) (d : α) :
    G.common R c d = G.hits R d := by
  apply totalEq;intro i mi;rw [h i mi];rfl

theorem commonParity (flat : G.Flat) {x c d : α} (ec : G.ext x c) (ed : G.ext x d)
    (ne : c ≠ d) {i : α} (mi : i ∈ G.nbrs x) (ic : G.adj i c) (id : G.adj i d) :
    G.common (G.nbrs x) c d % 2 = 1 := by
  have t := G.oddTriple flat i c d x ic id (by rw [G.sym];exact G.memNbr.mp mi)
    ne ec.1.symm ed.1.symm
  unfold common
  rw [G.sumNbr x (fun y => G.adj y c && G.adj y d)]
  refine Eq.trans ?_ t
  unfold triple
  congr 1;apply totalEq;intro y _
  rw [G.sym y c,G.sym y d,Bool.and_assoc]

theorem commonSum {x a b : α} (P : G.Profile x a b) (c d : α) :
    G.common (G.block x a) c d + G.common (G.block x b) c d +
      G.common (G.inactive x) c d = G.common (G.nbrs x) c d := by
  let f := fun y => G.adj y c && G.adj y d
  unfold common block inactive
  rw [crossFilter _ _ f,crossFilter _ _ f,crossFilter _ _ f,← total_add,← total_add]
  apply totalEq;intro i mi
  have h := G.partitionBit P mi
  simp only [block,inactive,List.mem_filter,mi,true_and,decide_eq_true_eq] at h
  cases t : f i with
  | false => change _ = (f i).toNat;simp [t]
  | true => change _ = (f i).toNat;simp [t];cases u : decide (0 < G.codeg x i) <;> simp [u] at h ⊢ <;> exact h

theorem pureThrough (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b i : α} (P : G.Profile x a b) (mi : i ∈ G.inactive x) :
    ∃ c ∈ G.exterior x, G.adj i c ∧ G.hits (G.block x a) c = 0 ∧ G.hits (G.block x b) c = 0 := by
  obtain ⟨is,it⟩ := G.inactiveMissing P mi
  have st : ∀ y ∈ G.block x a, y ∉ G.block x b := fun y m n =>
    P.ne ((G.sameBlock flat P.ha m).symm.trans (G.sameBlock flat P.hb n))
  obtain ⟨c,mc,sc,tc⟩ := G.missesTwo flat conn odd (G.singleCut mi)
    (G.blockCut flat P.ha) (G.blockCut flat P.hb)
    (by intro j m;simp;intro e;subst j;contradiction)
    (by intro j m;simp;intro e;subst j;contradiction) st
  obtain ⟨m,h⟩ := List.mem_filter.mp mc
  exact ⟨c,m,by simpa [mix,plus,zeroV] using h,(G.missBit flat P.ha (G.memExt.mp m)).mpr sc,
    (G.missBit flat P.hb (G.memExt.mp m)).mpr tc⟩



omit [DecidableEq α] in
theorem fullHits {R : List α} {c : α} (e : G.hits R c = R.length) :
    ∀ i ∈ R, G.adj i c := by
  unfold hits at e
  rw [← filterSum R (fun i => G.adj i c)] at e
  exact List.filter_eq_self.mp (List.Sublist.eq_of_length List.filter_sublist e)

theorem oneGap {R : List α} (nd : R.Nodup) {c : α}
    (size : G.hits R c + 1 = R.length) :
    ∃ e ∈ R, G.adj e c = false ∧ ∀ d,
      G.common R c d + (G.adj e d).toNat = G.hits R d := by
  have ex : ∃ e ∈ R, G.adj e c = false := by
    apply Classical.byContradiction;intro no
    have eq : G.hits R c = R.length := by
      unfold hits
      rw [totalEq (g := fun _ => 1) (by
        intro i mi;cases h : G.adj i c with
        | true => rfl
        | false => exact False.elim (no ⟨i,mi,h⟩)),constantSum,Nat.mul_one]
    omega
  obtain ⟨e,me,h⟩ := ex
  have l := removeLength R e nd me
  have all : G.hits (R.filter (· != e)) c = (R.filter (· != e)).length := by
    unfold hits at *
    rw [splitPoint R e nd me,h,Bool.toNat_false] at size;omega
  refine ⟨e,me,h,?_⟩
  intro d
  have t := G.commonAll (G.fullHits all) d
  unfold common hits at t ⊢
  rw [splitPoint R e nd me,splitPoint R e nd me (fun i => (G.adj i d).toNat),t,h]
  simp [Nat.add_comm]

theorem twoCommon {R : List α} (nd : R.Nodup) {i j c d : α}
    (mi : i ∈ R) (mj : j ∈ R) (ne : i ≠ j)
    (ic : G.adj i c) (id : G.adj i d) (jc : G.adj j c) (jd : G.adj j d) :
    2 ≤ G.common R c d := by
  have m : j ∈ R.filter (· != i) := List.mem_filter.mpr ⟨mj,by simp [ne.symm]⟩
  unfold common
  rw [splitPoint R i nd mi,splitPoint _ j (nd.sublist List.filter_sublist) m]
  simp [ic,id,jc,jd];omega



theorem distinguished (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b : α} (P : G.Profile x a b) :
    ∃ e ∈ G.inactive x, ∀ d ∈ G.selected x (G.block x a), G.adj e d →
      G.hits (G.block x b) d = 0 ∧ G.hits (G.inactive x) d = 1 := by
  obtain ⟨_,_,four,_⟩ := G.onlySix flat conn odd P
  obtain ⟨c,mc,three⟩ := G.tripleSide flat conn odd P
  obtain ⟨ec,ac,bc,_⟩ := G.sideFacts flat P mc
  have nd : (G.inactive x).Nodup := (G.nbrUnique x).sublist List.filter_sublist
  obtain ⟨e,me,ec0,gap⟩ := G.oneGap nd (c := c) (by omega)
  refine ⟨e,me,?_⟩
  intro d md ed
  obtain ⟨m,h⟩ := List.mem_filter.mp md
  have exd := G.memExt.mp m
  have ad : G.hits (G.block x a) d % 2 = 1 := by unfold hits;rw [← mixEval,h];rfl
  have even := flat.1 x d exd.1.symm
  have load := G.loadSum P d
  have bp := G.oddHit flat P.hb exd
  have count : G.hits (G.inactive x) d = 1 := by
    have r := G.hitsPos.mpr (show ∃ i ∈ G.inactive x, G.adj i d from ⟨e,me,ed⟩)
    by_cases single : G.hits (G.inactive x) d = 1
    · exact single
    have g := gap d
    rw [ed,Bool.toNat_true] at g
    have pos : 0 < G.common (G.inactive x) c d := by omega
    obtain ⟨j,mj,t⟩ := (positiveBit (G.inactive x) (fun i => G.adj i c && G.adj i d)).mp pos
    obtain ⟨jc,jd⟩ := (Bool.and_eq_true _ _).mp t
    have ej : e ≠ j := by intro eq;subst j;rw [ec0] at jc;contradiction
    have xj := (List.mem_filter.mp mj).1
    obtain ⟨k,mk,jk,ak,bk⟩ := G.pureThrough flat conn odd P mj
    have ek := G.memExt.mp mk
    have kc : k ≠ c := by intro eq;subst k;omega
    have kd : k ≠ d := by intro eq;subst k;omega
    have sum (l) : G.common (G.nbrs x) k l = G.common (G.inactive x) k l := by
      rw [← G.commonSum P,G.commonZero ak,G.commonZero bk];simp
    have pc := G.commonParity flat ek ec kc xj jk jc
    have pd := G.commonParity flat ek exd kd xj jk jd
    rw [sum c,G.commonSym] at pc
    have kload := G.loadSum P k
    have keven := flat.1 x k ek.1.symm
    have ek1 : G.adj e k := by
      have q := gap k
      cases z : G.adj e k with
      | true => rfl
      | false => rw [z,Bool.toNat_false] at q;omega
    rw [sum d] at pd
    have lo := G.twoCommon nd me mj ej ek1 ed jk jd
    have hi : G.common (G.inactive x) k d ≤ G.hits (G.inactive x) k := by
      rw [G.commonSym]
      exact inclCount _ (fun i => G.adj i d) (fun i => G.adj i k)
    have lim := G.hitLe (G.inactive x) k
    have top : G.hits (G.inactive x) k = (G.inactive x).length := by omega
    rw [G.commonAll (G.fullHits top) d] at pd
    have bd : G.hits (G.block x b) d = 0 := by omega
    have cd : c ≠ d := by intro eq;subst c;omega
    have contradictionParity := G.commonParity flat ec exd cd xj jc jd
    rw [← G.commonSum P,G.commonZero ac,G.commonSym (G.block x b),G.commonZero bd] at contradictionParity
    omega
  exact ⟨by omega,count⟩

#print axioms distinguished

theorem excludeSix (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b : α} (P : G.Profile x a b) : False := by
  obtain ⟨a5,_,_,_,cap,_⟩ := G.onlySix flat conn odd P
  obtain ⟨e,me,h⟩ := G.distinguished flat conn odd P
  let D := (G.selected x (G.block x a)).filter (G.adj e)
  have ex (c) (mc : c ∈ D) : G.ext x c :=
    G.memExt.mp (List.mem_filter.mp (List.mem_filter.mp mc).1).1
  have bound : D.length ≤ (G.block x a).length := by
    have nd : D.Nodup :=
      ((G.unique.sublist List.filter_sublist).sublist List.filter_sublist).sublist List.filter_sublist
    apply dualBound _ _ nd G.adj G.adj
    intro c mc d md
    obtain ⟨sc,ec⟩ := List.mem_filter.mp mc
    obtain ⟨sd,ed⟩ := List.mem_filter.mp md
    have eq : ip (G.block x a) (G.adj c) (G.adj d) = G.common (G.block x a) c d % 2 := by
      unfold ip common;congr 1;apply totalEq;intro i _
      rw [G.sym c i,G.sym d i]
    rw [eq]
    by_cases ne : c = d
    · subst d
      have u := (List.mem_filter.mp sc).2
      have q := mixEval G.adj (G.block x a) c
      rw [u] at q
      simp only [common,Bool.and_self,decide_true];exact q.symm
    · obtain ⟨bc,one⟩ := h c sc ec
      have l : G.common (G.inactive x) c d = 1 := by
        have lo : 0 < G.common (G.inactive x) c d :=
          (positiveBit _ (fun i => G.adj i c && G.adj i d)).mpr ⟨e,me,by simp [ec,ed]⟩
        have hi : G.common (G.inactive x) c d ≤ G.hits (G.inactive x) c := by
          rw [G.commonSym]
          exact inclCount _ (fun i => G.adj i d) (fun i => G.adj i c)
        omega
      have t := G.commonParity flat (ex c mc) (ex d md) ne (List.mem_filter.mp me).1 ec ed
      rw [← G.commonSum P,G.commonZero bc,l] at t
      simp [ne];omega
  obtain ⟨m,zero⟩ := List.mem_filter.mp me
  simp at zero
  have cnt := G.outerCount (G.memNbr.mp m)
  rw [← G.regular flat conn x e,P.degree,G.splitMiss flat P.ha,
    ← filterSum _ (G.adj e),← filterSum _ (G.adj e)] at cnt
  have le := List.length_filter_le (G.adj e) (G.missed x (G.block x a))
  unfold D at bound
  omega

theorem degreeSixteen63 (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (base : α) (high : 16 ≤ G.deg base) : 63 ≤ G.V.length := by
  by_cases small : G.V.length ≤ 61
  · obtain ⟨x,a,b,P⟩ := G.getProfile flat conn odd base high small
    exact False.elim (G.excludeSix flat conn odd P)
  omega

#print axioms excludeSix
#print axioms degreeSixteen63
#check degreeSixteen63
end PC90318.Graph
