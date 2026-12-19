import TightFive

namespace PC90318.Graph
open Walsh
variable {α : Type} (G : Graph α) [DecidableEq α]

structure ProfileSix (x a b : α) : Prop where
  degree : G.deg x = 16
  small : G.V.length ≤ 67
  ha : G.adj x a
  hb : G.adj x b
  actA : 0 < G.codeg x a
  actB : 0 < G.codeg x b
  ne : G.block x a ≠ G.block x b
  cover : G.Cover x (fun y => decide (0 < G.codeg x y)) [G.block x a,G.block x b]
  low : (G.block x a).length ≤ 5
  four : (G.inactive x).length = 4
  cap : (G.missed x (G.block x a)).length ≤ 11
  order : (G.block x a).length ≤ (G.block x b).length

theorem inactiveSizeSix {x a b : α} (P : G.ProfileSix x a b) :
    (G.inactive x).length + ((G.block x a).length + (G.block x b).length) = 16 := by
  have e := splitFilter (G.nbrs x) (fun _ => true) (fun i => decide (0 < G.codeg x i))
  rw [List.filter_eq_self.mpr (show ∀ i ∈ G.nbrs x, true = true by simp)] at e
  simp at e
  have h := P.cover.2.2
  simp at h
  have d := P.degree
  unfold deg at d
  unfold inactive;omega

theorem partitionBitSix {x a b : α} (P : G.ProfileSix x a b) {y : α} (my : y ∈ G.nbrs x) :
    (decide (y ∈ G.block x a)).toNat + (decide (y ∈ G.block x b)).toNat +
      (decide (y ∈ G.inactive x)).toNat = 1 := by
  have h := P.cover.2.1 y my
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at h
  rw [h];by_cases c : 0 < G.codeg x y <;> simp [inactive,my,c]

theorem loadSumSix {x a b : α} (P : G.ProfileSix x a b) (c : α) :
    G.hits (G.block x a) c + G.hits (G.block x b) c + G.hits (G.inactive x) c =
      G.codeg x c := by
  have e (q : α → Bool) := G.load (R := (G.nbrs x).filter q)
    ((G.nbrUnique x).sublist List.filter_sublist) List.filter_sublist.subset (G.nbrUnique x) c
  rw [← G.hitsNbr,block,block,inactive,e,e,e,← total_add,← total_add]
  apply totalEq;intro i mi
  cases h : G.adj i c with
  | false => simp
  | true => simp only [Bool.and_true,Bool.toNat_true];exact G.partitionBitSix P mi

theorem inactiveMissingSix {x a b : α} (P : G.ProfileSix x a b) {y : α} (m : y ∈ G.inactive x) :
    y ∉ G.block x a ∧ y ∉ G.block x b := by
  have t := G.partitionBitSix P (List.mem_filter.mp m).1
  simp [m] at t
  exact t

theorem sideFactsSix (flat : G.Flat) {x a b c : α} (P : G.ProfileSix x a b)
    (mc : c ∈ G.side x a b) :
    G.ext x c ∧ G.hits (G.block x a) c = 0 ∧ G.hits (G.block x b) c % 2 = 1 ∧
    G.hits (G.inactive x) c % 2 = 1 := by
  obtain ⟨m,h⟩ := List.mem_filter.mp mc
  obtain ⟨ec,z⟩ := List.mem_filter.mp m
  have e := G.memExt.mp ec
  have t := of_decide_eq_true z
  have u : G.hits (G.block x b) c % 2 = 1 := by unfold hits;rw [← mixEval,h];rfl
  have := G.loadSumSix P c
  have := flat.1 x c e.1.symm
  exact ⟨e,t,u,by omega⟩

theorem sideDegreeSix (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b i : α} (P : G.ProfileSix x a b) (mi : i ∈ G.inactive x) :
    3 ≤ total (G.side x a b) (fun c => (G.adj i c).toNat) := by
  let D := (G.side x a b).filter (G.adj i)
  have both (y) (my : y ∈ G.block x b) :
      total D (fun c => (G.adj y c).toNat) % 2 = 1 := by
    have xi := G.memNbr.mp (List.mem_filter.mp mi).1
    have xy := G.memNbr.mp (List.mem_filter.mp my).1
    have ny : y ∉ G.block x a :=
      fun h => P.ne ((G.sameBlock flat P.ha h).symm.trans (G.sameBlock flat P.hb my))
    have no := G.inactiveMissingSix P mi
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
      (fun c mc => (G.sideFactsSix flat P (List.mem_filter.mp mc).1).2.2.1)
    rw [constantSum,Nat.mul_one] at t
    exact t.symm.trans q
  have notOne : D.length ≠ 1 := by
    intro h
    obtain ⟨c,eq⟩ := List.length_eq_one_iff.mp h
    have mc : c ∈ D := by rw [eq];simp
    obtain ⟨y,my,no⟩ := G.absentLabel flat P.hb P.actB
      (G.sideFactsSix flat P (List.mem_filter.mp mc).1).1
    have := both y my
    simp [eq,total,no] at this
  rw [← filterSum]
  change 3 ≤ D.length
  omega

theorem tripleSideSix (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b : α} (P : G.ProfileSix x a b) :
    ∃ c ∈ G.side x a b, G.hits (G.inactive x) c = 3 := by
  have four := P.four
  have cap := P.cap
  apply Classical.byContradiction;intro no
  have e : total (G.side x a b) (G.hits (G.inactive x)) =
      total (G.side x a b) (fun _ => 1) := by
    apply totalEq;intro c mc
    have := (G.sideFactsSix flat P mc).2.2.2
    have := G.hitLe (G.inactive x) c
    have ne : G.hits (G.inactive x) c ≠ 3 := fun h => no ⟨c,mc,h⟩
    omega
  have h := sumLe (G.inactive x) (fun _ => 3)
    (fun i => total (G.side x a b) (fun c => (G.adj i c).toNat))
    (fun i mi => G.sideDegreeSix flat conn odd P mi)
  rw [constantSum,swapTotal (G.inactive x) (G.side x a b) (fun i c => (G.adj i c).toNat)] at h
  have l : (G.side x a b).length ≤ (G.missed x (G.block x a)).length :=
    List.length_filter_le _ _
  rw [constantSum] at e
  unfold hits at e;omega

#print axioms tripleSideSix

theorem commonSumSix {x a b : α} (P : G.ProfileSix x a b) (c d : α) :
    G.common (G.block x a) c d + G.common (G.block x b) c d +
      G.common (G.inactive x) c d = G.common (G.nbrs x) c d := by
  let f := fun y => G.adj y c && G.adj y d
  unfold common block inactive
  rw [crossFilter _ _ f,crossFilter _ _ f,crossFilter _ _ f,← total_add,← total_add]
  apply totalEq;intro i mi
  have h := G.partitionBitSix P mi
  simp only [block,inactive,List.mem_filter,mi,true_and,decide_eq_true_eq] at h
  cases t : f i with
  | false => change _ = (f i).toNat;simp [t]
  | true => change _ = (f i).toNat;simp [t];cases u : decide (0 < G.codeg x i) <;> simp [u] at h ⊢ <;> exact h

theorem pureThroughSix (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b i : α} (P : G.ProfileSix x a b) (mi : i ∈ G.inactive x) :
    ∃ c ∈ G.exterior x, G.adj i c ∧ G.hits (G.block x a) c = 0 ∧ G.hits (G.block x b) c = 0 := by
  obtain ⟨is,it⟩ := G.inactiveMissingSix P mi
  have st : ∀ y ∈ G.block x a, y ∉ G.block x b := fun y m n =>
    P.ne ((G.sameBlock flat P.ha m).symm.trans (G.sameBlock flat P.hb n))
  obtain ⟨c,mc,sc,tc⟩ := G.missesTwo flat conn odd (G.singleCut mi)
    (G.blockCut flat P.ha) (G.blockCut flat P.hb)
    (by intro j m;simp;intro e;subst j;contradiction)
    (by intro j m;simp;intro e;subst j;contradiction) st
  obtain ⟨m,h⟩ := List.mem_filter.mp mc
  exact ⟨c,m,by simpa [mix,plus,zeroV] using h,(G.missBit flat P.ha (G.memExt.mp m)).mpr sc,
    (G.missBit flat P.hb (G.memExt.mp m)).mpr tc⟩

theorem distinguishedSix (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b : α} (P : G.ProfileSix x a b) :
    ∃ e ∈ G.inactive x, ∀ d ∈ G.selected x (G.block x a), G.adj e d →
      G.hits (G.block x b) d = 0 ∧ G.hits (G.inactive x) d = 1 := by
  have four := P.four
  obtain ⟨c,mc,three⟩ := G.tripleSideSix flat conn odd P
  obtain ⟨ec,ac,bc,_⟩ := G.sideFactsSix flat P mc
  have nd : (G.inactive x).Nodup := (G.nbrUnique x).sublist List.filter_sublist
  obtain ⟨e,me,ec0,gap⟩ := G.oneGap nd (c := c) (by omega)
  refine ⟨e,me,?_⟩
  intro d md ed
  obtain ⟨m,h⟩ := List.mem_filter.mp md
  have exd := G.memExt.mp m
  have ad : G.hits (G.block x a) d % 2 = 1 := by unfold hits;rw [← mixEval,h];rfl
  have even := flat.1 x d exd.1.symm
  have load := G.loadSumSix P d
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
    obtain ⟨k,mk,jk,ak,bk⟩ := G.pureThroughSix flat conn odd P mj
    have ek := G.memExt.mp mk
    have kc : k ≠ c := by intro eq;subst k;omega
    have kd : k ≠ d := by intro eq;subst k;omega
    have sum (l) : G.common (G.nbrs x) k l = G.common (G.inactive x) k l := by
      rw [← G.commonSumSix P,G.commonZero ak,G.commonZero bk];simp
    have pc := G.commonParity flat ek ec kc xj jk jc
    have pd := G.commonParity flat ek exd kd xj jk jd
    rw [sum c,G.commonSym] at pc
    have kload := G.loadSumSix P k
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
    rw [← G.commonSumSix P,G.commonZero ac,G.commonSym (G.block x b),G.commonZero bd] at contradictionParity
    omega
  exact ⟨by omega,count⟩

#print axioms distinguishedSix


theorem missedAvoid (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b i : α} (ha : G.adj x a) (hb : G.adj x b) (act : 0 < G.codeg x b)
    (ne : G.block x a ≠ G.block x b) (mi : i ∈ G.inactive x)
    (ia : i ∉ G.block x a) (ib : i ∉ G.block x b) :
    ((G.missed x (G.block x a)).filter (G.adj i)).length + 3 ≤
      (G.missed x (G.block x a)).length := by
  let M := G.missed x (G.block x a)
  let D := (G.side x a b).filter (fun c => !G.adj i c)
  have both (y) (my : y ∈ G.block x b) :
      total D (fun c => (G.adj y c).toNat) % 2 = 1 := by
    have xi := G.memNbr.mp (List.mem_filter.mp mi).1
    have xy := G.memNbr.mp (List.mem_filter.mp my).1
    have ny : y ∉ G.block x a :=
      fun h => ne ((G.sameBlock flat ha h).symm.trans (G.sameBlock flat hb my))
    have h := G.missedGram flat conn odd ha xi xy ia ny
    have t := G.missedGram flat conn odd ha xy xy ny ny
    rw [G.inactiveBlock flat mi] at h
    have yi : y ≠ i := by intro e;subst y;exact ib my
    simp [ip,yi] at h
    simp [ip,G.selfLink flat x y xy] at t
    have eq : total D (fun c => (G.adj y c).toNat) +
        total M (fun c => (G.adj i c && G.adj y c).toNat) =
        total M (fun c => (G.adj y c).toNat) := by
      unfold D side M
      rw [crossFilter _ _ (G.adj y),sumFiltered,← total_add]
      apply totalEq;intro c mc
      cases u : G.adj y c with
      | false => simp
      | true =>
        rw [if_pos (G.inBit flat hb my (G.memExt.mp (List.mem_filter.mp mc).1) u)]
        cases G.adj i c <;> simp
    unfold M at eq;omega
  have ex (c) (mc : c ∈ D) : G.ext x c :=
    G.memExt.mp (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp mc).1).1).1
  have parity : D.length % 2 = 1 := by
    have q := modEq (L := G.block x b)
      (f := fun y => total D (fun c => (G.adj y c).toNat))
      (g := fun _ => 1) both
    rw [swapTotal (G.block x b) D (fun y c => (G.adj y c).toNat),constantSum,
      Nat.mul_one,G.blockOdd flat x b hb] at q
    have t := modEq (L := D) (f := G.hits (G.block x b)) (g := fun _ => 1) (by
      intro c mc
      have u := (List.mem_filter.mp (List.mem_filter.mp mc).1).2
      unfold hits;rw [← mixEval,u];rfl)
    rw [constantSum,Nat.mul_one] at t
    exact t.symm.trans q
  have notOne : D.length ≠ 1 := by
    intro h
    obtain ⟨c,eq⟩ := List.length_eq_one_iff.mp h
    have mc : c ∈ D := by rw [eq];simp
    obtain ⟨y,my,no⟩ := G.absentLabel flat hb act (ex c mc)
    have := both y my
    simp [eq,total,no] at this
  have bound : (M.filter (G.adj i)).length + D.length ≤ M.length := by
    unfold D side M
    rw [List.filter_filter,filterSum,filterSum,← total_add]
    refine Nat.le_trans (sumLe _ _ (fun _ => 1) ?_) (by simp [constantSum])
    intro c _
    cases G.adj i c <;> cases mix G.adj (G.block x b) c <;> simp
  unfold M at bound;omega

theorem excludeSix67 (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b : α} (P : G.ProfileSix x a b) : False := by
  have a5 := P.low
  have cap := P.cap
  obtain ⟨e,me,h⟩ := G.distinguishedSix flat conn odd P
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
      rw [← G.commonSumSix P,G.commonZero bc,l] at t
      simp [ne];omega
  obtain ⟨m,zero⟩ := List.mem_filter.mp me
  simp at zero
  have cnt := G.outerCount (G.memNbr.mp m)
  rw [← G.regular flat conn x e,P.degree,G.splitMiss flat P.ha,
    ← filterSum _ (G.adj e),← filterSum _ (G.adj e)] at cnt
  obtain ⟨ia,ib⟩ := G.inactiveMissingSix P me
  have le := G.missedAvoid flat conn odd P.ha P.hb P.actB P.ne me ia ib
  unfold D at bound
  omega

#print axioms excludeSix67
