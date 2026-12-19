import Lift
import Rank93

namespace PC90318.Graph
open Walsh
variable {α : Type} (G : Graph α) [DecidableEq α]

structure Profile20 (x a b : α) : Prop where
  degree : G.deg x = 20
  small : G.V.length ≤ 73
  ha : G.adj x a
  hb : G.adj x b
  actA : 0 < G.codeg x a
  actB : 0 < G.codeg x b
  ne : G.block x a ≠ G.block x b
  cover : G.Cover x (fun y => decide (0 < G.codeg x y)) [G.block x a,G.block x b]
  low : 7 ≤ (G.block x a).length
  order : (G.block x a).length ≤ (G.block x b).length

theorem inactiveSize20 {x a b : α} (P : G.Profile20 x a b) :
    (G.inactive x).length + ((G.block x a).length + (G.block x b).length) = 20 := by
  have e := splitFilter (G.nbrs x) (fun _ => true) (fun i => decide (0 < G.codeg x i))
  rw [List.filter_eq_self.mpr (show ∀ i ∈ G.nbrs x, true = true by simp)] at e
  simp at e
  have h := P.cover.2.2
  simp at h
  have d := P.degree
  unfold deg at d
  unfold inactive;omega

theorem partitionBit20 {x a b : α} (P : G.Profile20 x a b) {y : α} (my : y ∈ G.nbrs x) :
    (decide (y ∈ G.block x a)).toNat + (decide (y ∈ G.block x b)).toNat +
      (decide (y ∈ G.inactive x)).toNat = 1 := by
  have h := P.cover.2.1 y my
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at h
  rw [h];by_cases c : 0 < G.codeg x y <;> simp [inactive,my,c]

theorem loadSum20 {x a b : α} (P : G.Profile20 x a b) (c : α) :
    G.hits (G.block x a) c + G.hits (G.block x b) c + G.hits (G.inactive x) c =
      G.codeg x c := by
  have e (q : α → Bool) := G.load (R := (G.nbrs x).filter q)
    ((G.nbrUnique x).sublist List.filter_sublist) List.filter_sublist.subset (G.nbrUnique x) c
  rw [← G.hitsNbr,block,block,inactive,e,e,e,← total_add,← total_add]
  apply totalEq;intro i mi
  cases h : G.adj i c with
  | false => simp
  | true => simp only [Bool.and_true,Bool.toNat_true];exact G.partitionBit20 P mi

theorem pureExists20 (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b : α} (P : G.Profile20 x a b) :
    ∃ c ∈ G.exterior x, G.hits (G.block x a) c = 0 ∧ G.hits (G.block x b) c = 0 := by
  obtain ⟨i,mi,is,it⟩ := G.inactiveWitness flat conn odd (by rw [P.degree];decide) P.cover
  have st : ∀ y ∈ G.block x a, y ∉ G.block x b := fun y m n =>
    P.ne ((G.sameBlock flat P.ha m).symm.trans (G.sameBlock flat P.hb n))
  obtain ⟨c,mc,sc,tc⟩ := G.missesTwo flat conn odd (G.singleCut mi)
    (G.blockCut flat P.ha) (G.blockCut flat P.hb)
    (by intro j m;simp;intro e;subst j;contradiction)
    (by intro j m;simp;intro e;subst j;contradiction) st
  have m := (List.mem_filter.mp mc).1
  exact ⟨c,m,(G.missBit flat P.ha (G.memExt.mp m)).mpr sc,
    (G.missBit flat P.hb (G.memExt.mp m)).mpr tc⟩

theorem inactiveTotal20 {x a b : α} (P : G.Profile20 x a b)
    (flat : G.Flat) (conn : G.Connected) :
    total (G.exterior x) (G.hits (G.inactive x)) = (G.inactive x).length * 19 := by
  unfold hits
  rw [swapTotal (G.exterior x) (G.inactive x) (fun c y => (G.adj y c).toNat),← constantSum]
  apply totalEq;intro i mi
  obtain ⟨m,h⟩ := List.mem_filter.mp mi
  simp at h
  have t := G.outerCount (G.memNbr.mp m)
  rw [← G.regular flat conn x i,P.degree] at t
  omega

theorem fourLoads20 (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b : α} (P : G.Profile20 x a b) (two : (G.inactive x).length = 2) :
    (G.both x a b).length ≤ 15 ∧ ∀ c ∈ G.both x a b, G.hits (G.inactive x) c = 0 := by
  obtain ⟨c,mc,ac,bc⟩ := G.pureExists20 flat conn odd P
  have ec := G.memExt.mp mc
  have le (d) (md : d ∈ G.exterior x) (ne : c ≠ d) : G.hits (G.inactive x) d ≤ 1 := by
    obtain ⟨i,mi,ic,id⟩ := G.pureExclusive flat ec (G.memExt.mp md) ne
    have m : i ∈ G.inactive x := G.noActiveHit flat P.cover ec
      ((G.missBit flat P.ha ec).mp ac) ((G.missBit flat P.hb ec).mp bc) i mi
      (by rw [G.sym];exact ic)
    have nd : (G.inactive x).Nodup := (G.nbrUnique x).sublist List.filter_sublist
    have l := removeLength _ i nd m
    have t := G.hitLe ((G.inactive x).filter (· != i)) d
    unfold hits at t ⊢
    rw [splitPoint _ i nd m,id,Bool.toNat_false];omega
  have zero (d) (md : d ∈ G.both x a b) : G.hits (G.inactive x) d = 0 := by
    obtain ⟨s,t⟩ := List.mem_filter.mp md
    obtain ⟨m,u⟩ := List.mem_filter.mp s
    have ed := G.memExt.mp m
    have na : G.hits (G.block x a) d ≠ 0 := by
      rw [Ne,G.missBit flat P.ha ed,u];simp
    have nb : G.hits (G.block x b) d ≠ 0 := by
      rw [Ne,G.missBit flat P.hb ed,t];simp
    have ne : c ≠ d := by intro h;subst d;contradiction
    have := le d m ne
    have := G.loadSum20 P d
    have := flat.1 x d ed.1.symm
    have := G.oddHit flat P.ha ed (by omega)
    have := G.oddHit flat P.hb ed (by omega)
    omega
  refine ⟨?_,zero⟩
  let f := fun d => mix G.adj (G.block x b) d && mix G.adj (G.block x a) d
  have n : (G.both x a b).length = total (G.exterior x) (fun d => (f d).toNat) := by
    rw [both,selected,List.filter_filter,filterSum]
  have sum : total (G.exterior x) (fun d => (f d).toNat + G.hits (G.inactive x) d) ≤
      total (G.exterior x) (fun d => 1 + (decide (d = c)).toNat) := by
    apply sumLe;intro d md
    cases h : f d with
    | true =>
      have m : d ∈ G.both x a b := by
        rw [both,selected,List.filter_filter];exact List.mem_filter.mpr ⟨md,h⟩
      simp [zero d m]
    | false =>
      by_cases eq : d = c
      · subst d;have := G.hitLe (G.inactive x) c;simp;omega
      have := le d md (Ne.symm eq);simp [eq];omega
  rw [total_add,total_add,← n,G.inactiveTotal20 P flat conn,constantSum,countOne (G.exterior x)
    (G.unique.sublist List.filter_sublist) c] at sum
  simp [mc,two] at sum
  have := G.distanceBound x
  have := P.degree
  have := P.small
  omega

theorem getProfile20 (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (base : α) (high : G.deg base = 20) (small : G.V.length ≤ 73) :
    ∃ x a b, G.Profile20 x a b := by
  obtain ⟨x,L,cover,even,sizes,_⟩ := G.blockSelection flat odd
  have reg := G.regular flat conn base x
  have mul := G.degreeFour flat conn odd x
  have r : G.deg x = 20 := by omega
  have dist := G.distanceBound x
  have tl : L.flatten.length ≤ G.deg x := by
    rw [cover.2.2];exact List.length_filter_le _ _
  have p4 := G.fourBlocks flat conn odd (by omega) cover
  have q : 2 ≤ L.length := by
    by_cases h : L = []
    · have cap := G.adjacencyRank77 flat conn odd (by omega)
      have := G.rankLower flat cover
      simp [h] at this;omega
    have nz := mt List.length_eq_zero_iff.mp h
    omega
  obtain ⟨R,hR,least⟩ := leastBlock L (by omega)
  have nd := G.activeDistinct flat cover
  have le : 0 < (L.erase R).length := by rw [List.length_erase_of_mem hR];omega
  obtain ⟨T,mt⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp le)
  have ne : R ≠ T := by intro e;subst T;exact nd.not_mem_erase mt
  have hT : T ∈ L := List.erase_subset mt
  have ha := sizes R hR
  have est := sizeEstimates L R.length (fun b hb => ⟨(sizes b hb).1,least b hb⟩)
  obtain ⟨a,ma,act,rfl⟩ := cover.1 R hR
  obtain ⟨b,mb,actb,rfl⟩ := cover.1 T hT
  have xa := G.memNbr.mp ma
  have xb := G.memNbr.mp mb
  have t := G.missingCount flat conn odd xa xb actb ne cover
  have th := G.threeBound flat conn xa act
  have five := G.fiveBound flat conn xa (by omega) act
  have a5 : 7 ≤ (G.block x a).length := by omega
  have q2 : L.length = 2 := by
    have := Nat.mul_le_mul_right L.length a5
    omega
  refine ⟨x,a,b,r,small,xa,xb,act,actb,ne,?_,a5,least _ hT⟩
  match L with
  | [] | [_] | _ :: _ :: _ :: _ => simp at q2
  | [A,B] =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hR hT
    rcases hR with h|h <;> rcases hT with k|k
    · exact False.elim (ne (h.trans k.symm))
    · rw [h,k];exact cover
    · rw [h,k];exact G.swapCover cover
    · exact False.elim (ne (h.trans k.symm))

theorem onlySix20 (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b : α} (P : G.Profile20 x a b) :
    (G.block x a).length = 7 ∧ (G.block x b).length = 9 ∧ (G.inactive x).length = 4 ∧
    8 ≤ (G.missed x (G.block x a)).length ∧ (G.missed x (G.block x a)).length ≤ 9 ∧ G.V.length = 73 := by
  have low := P.small
  have size := G.inactiveSize20 P
  have r := P.degree
  have p := G.fourBlocks flat conn odd (by omega) P.cover
  have m := G.missingCount flat conn odd P.ha P.hb P.actB P.ne P.cover
  simp at p m
  have := G.distanceBound x
  have := G.blockOdd flat x a P.ha
  have := G.blockOdd flat x b P.hb
  have := P.low
  have := P.order
  by_cases two : (G.inactive x).length = 2
  · have ub := (G.fourLoads20 flat conn odd P two).1
    obtain ⟨F,flag,len,_⟩ := G.stacked flat conn odd P.ha P.hb P.ne
    have nd : (G.both x a b).Nodup :=
      ((G.unique.sublist List.filter_sublist).sublist List.filter_sublist).sublist List.filter_sublist
    have le := triBound nd flag
    omega
  have s := G.splitMiss flat P.ha (fun _ => 1)
  simp only [constantSum,Nat.mul_one] at s
  have w := G.colorBound flat conn odd P.ha P.actA (by omega)
  omega

theorem inactiveMissing20 {x a b : α} (P : G.Profile20 x a b) {y : α} (m : y ∈ G.inactive x) :
    y ∉ G.block x a ∧ y ∉ G.block x b := by
  have t := G.partitionBit20 P (List.mem_filter.mp m).1
  simp [m] at t
  exact t

theorem sideFacts20 (flat : G.Flat) {x a b c : α} (P : G.Profile20 x a b)
    (mc : c ∈ G.side x a b) :
    G.ext x c ∧ G.hits (G.block x a) c = 0 ∧ G.hits (G.block x b) c % 2 = 1 ∧
    G.hits (G.inactive x) c % 2 = 1 := by
  obtain ⟨m,h⟩ := List.mem_filter.mp mc
  obtain ⟨ec,z⟩ := List.mem_filter.mp m
  have e := G.memExt.mp ec
  have t := of_decide_eq_true z
  have u : G.hits (G.block x b) c % 2 = 1 := by unfold hits;rw [← mixEval,h];rfl
  have := G.loadSum20 P c
  have := flat.1 x c e.1.symm
  exact ⟨e,t,u,by omega⟩

theorem sideDegree20 (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b i : α} (P : G.Profile20 x a b) (mi : i ∈ G.inactive x) :
    3 ≤ total (G.side x a b) (fun c => (G.adj i c).toNat) := by
  let D := (G.side x a b).filter (G.adj i)
  have both (y) (my : y ∈ G.block x b) :
      total D (fun c => (G.adj y c).toNat) % 2 = 1 := by
    have xi := G.memNbr.mp (List.mem_filter.mp mi).1
    have xy := G.memNbr.mp (List.mem_filter.mp my).1
    have ny : y ∉ G.block x a :=
      fun h => P.ne ((G.sameBlock flat P.ha h).symm.trans (G.sameBlock flat P.hb my))
    have no := G.inactiveMissing20 P mi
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
      (fun c mc => (G.sideFacts20 flat P (List.mem_filter.mp mc).1).2.2.1)
    rw [constantSum,Nat.mul_one] at t
    exact t.symm.trans q
  have notOne : D.length ≠ 1 := by
    intro h
    obtain ⟨c,eq⟩ := List.length_eq_one_iff.mp h
    have mc : c ∈ D := by rw [eq];simp
    obtain ⟨y,my,no⟩ := G.absentLabel flat P.hb P.actB
      (G.sideFacts20 flat P (List.mem_filter.mp mc).1).1
    have := both y my
    simp [eq,total,no] at this
  rw [← filterSum]
  change 3 ≤ D.length
  omega

theorem tripleSide20 (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b : α} (P : G.Profile20 x a b) :
    ∃ c ∈ G.side x a b, G.hits (G.inactive x) c = 3 := by
  obtain ⟨_,_,four,_,cap,_⟩ := G.onlySix20 flat conn odd P
  apply Classical.byContradiction;intro no
  have e : total (G.side x a b) (G.hits (G.inactive x)) =
      total (G.side x a b) (fun _ => 1) := by
    apply totalEq;intro c mc
    have := (G.sideFacts20 flat P mc).2.2.2
    have := G.hitLe (G.inactive x) c
    have ne : G.hits (G.inactive x) c ≠ 3 := fun h => no ⟨c,mc,h⟩
    omega
  have h := sumLe (G.inactive x) (fun _ => 3)
    (fun i => total (G.side x a b) (fun c => (G.adj i c).toNat))
    (fun i mi => G.sideDegree20 flat conn odd P mi)
  rw [constantSum,swapTotal (G.inactive x) (G.side x a b) (fun i c => (G.adj i c).toNat)] at h
  have l : (G.side x a b).length ≤ (G.missed x (G.block x a)).length :=
    List.length_filter_le _ _
  rw [constantSum] at e
  unfold hits at e;omega

#print axioms tripleSide20

theorem commonSum20 {x a b : α} (P : G.Profile20 x a b) (c d : α) :
    G.common (G.block x a) c d + G.common (G.block x b) c d +
      G.common (G.inactive x) c d = G.common (G.nbrs x) c d := by
  let f := fun y => G.adj y c && G.adj y d
  unfold common block inactive
  rw [crossFilter _ _ f,crossFilter _ _ f,crossFilter _ _ f,← total_add,← total_add]
  apply totalEq;intro i mi
  have h := G.partitionBit20 P mi
  simp only [block,inactive,List.mem_filter,mi,true_and,decide_eq_true_eq] at h
  cases t : f i with
  | false => change _ = (f i).toNat;simp [t]
  | true => change _ = (f i).toNat;simp [t];cases u : decide (0 < G.codeg x i) <;> simp [u] at h ⊢ <;> exact h

theorem pureThrough20 (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b i : α} (P : G.Profile20 x a b) (mi : i ∈ G.inactive x) :
    ∃ c ∈ G.exterior x, G.adj i c ∧ G.hits (G.block x a) c = 0 ∧ G.hits (G.block x b) c = 0 := by
  obtain ⟨is,it⟩ := G.inactiveMissing20 P mi
  have st : ∀ y ∈ G.block x a, y ∉ G.block x b := fun y m n =>
    P.ne ((G.sameBlock flat P.ha m).symm.trans (G.sameBlock flat P.hb n))
  obtain ⟨c,mc,sc,tc⟩ := G.missesTwo flat conn odd (G.singleCut mi)
    (G.blockCut flat P.ha) (G.blockCut flat P.hb)
    (by intro j m;simp;intro e;subst j;contradiction)
    (by intro j m;simp;intro e;subst j;contradiction) st
  obtain ⟨m,h⟩ := List.mem_filter.mp mc
  exact ⟨c,m,by simpa [mix,plus,zeroV] using h,(G.missBit flat P.ha (G.memExt.mp m)).mpr sc,
    (G.missBit flat P.hb (G.memExt.mp m)).mpr tc⟩

theorem distinguished20 (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b : α} (P : G.Profile20 x a b) :
    ∃ e ∈ G.inactive x, ∀ d ∈ G.selected x (G.block x a), G.adj e d →
      G.hits (G.block x b) d = 0 ∧ G.hits (G.inactive x) d = 1 := by
  obtain ⟨_,_,four,_⟩ := G.onlySix20 flat conn odd P
  obtain ⟨c,mc,three⟩ := G.tripleSide20 flat conn odd P
  obtain ⟨ec,ac,bc,_⟩ := G.sideFacts20 flat P mc
  have nd : (G.inactive x).Nodup := (G.nbrUnique x).sublist List.filter_sublist
  obtain ⟨e,me,ec0,gap⟩ := G.oneGap nd (c := c) (by omega)
  refine ⟨e,me,?_⟩
  intro d md ed
  obtain ⟨m,h⟩ := List.mem_filter.mp md
  have exd := G.memExt.mp m
  have ad : G.hits (G.block x a) d % 2 = 1 := by unfold hits;rw [← mixEval,h];rfl
  have even := flat.1 x d exd.1.symm
  have load := G.loadSum20 P d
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
    obtain ⟨k,mk,jk,ak,bk⟩ := G.pureThrough20 flat conn odd P mj
    have ek := G.memExt.mp mk
    have kc : k ≠ c := by intro eq;subst k;omega
    have kd : k ≠ d := by intro eq;subst k;omega
    have sum (l) : G.common (G.nbrs x) k l = G.common (G.inactive x) k l := by
      rw [← G.commonSum20 P,G.commonZero ak,G.commonZero bk];simp
    have pc := G.commonParity flat ek ec kc xj jk jc
    have pd := G.commonParity flat ek exd kd xj jk jd
    rw [sum c,G.commonSym] at pc
    have kload := G.loadSum20 P k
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
    rw [← G.commonSum20 P,G.commonZero ac,G.commonSym (G.block x b),G.commonZero bd] at contradictionParity
    omega
  exact ⟨by omega,count⟩

#print axioms distinguished20

theorem excludeSix20 (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b : α} (P : G.Profile20 x a b) : False := by
  obtain ⟨a5,_,_,_,cap,_⟩ := G.onlySix20 flat conn odd P
  obtain ⟨e,me,h⟩ := G.distinguished20 flat conn odd P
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
      rw [← G.commonSum20 P,G.commonZero bc,l] at t
      simp [ne];omega
  obtain ⟨m,zero⟩ := List.mem_filter.mp me
  simp at zero
  have cnt := G.outerCount (G.memNbr.mp m)
  rw [← G.regular flat conn x e,P.degree,G.splitMiss flat P.ha,
    ← filterSum _ (G.adj e),← filterSum _ (G.adj e)] at cnt
  have le := List.length_filter_le (G.adj e) (G.missed x (G.block x a))
  unfold D at bound
  omega

theorem degreeTwenty75 (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (base : α) (high : 20 ≤ G.deg base) : 75 ≤ G.V.length := by
  apply Nat.le_of_not_gt; intro low
  have h := G.highDegree75 flat conn odd base
  have := G.degreeFour flat conn odd base
  obtain ⟨x,a,b,P⟩ := G.getProfile20 flat conn odd base (by omega) (by omega)
  exact G.excludeSix20 flat conn odd P

theorem residual16 (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (order : 3 < G.V.length) (small : G.V.length ≤ 73) (base : α) :
    G.deg base = 16 := by
  have := G.nonzeroDegree conn order base
  have := G.degreeNotFour flat conn odd base
  have := G.degreeNotEight flat conn odd base
  have := G.degreeFour flat conn odd base
  have cap := G.degreeTwenty75 flat conn odd base
  by_cases t : G.deg base = 12
  · obtain ⟨x,no,h⟩ := G.evenWitness flat odd 42
    have d := (G.regular flat conn x base).trans t
    have e := Local12.classification _ _ _ (G.localConditions flat conn odd d no)
    rw [G.localSpecial,h] at e;contradiction
  omega
#print axioms degreeTwenty75
#print axioms residual16

theorem degreeBands (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (base : α) (high : 28 ≤ G.deg base) : 87 ≤ G.V.length ∧ (32 ≤ G.deg base → 95 ≤ G.V.length) := by
  apply Classical.byContradiction;intro low
  obtain ⟨x,L,c,even,sizes,_⟩ := G.blockSelection flat odd
  have reg := G.regular flat conn base x
  have mult := G.degreeFour flat conn odd x
  have dist := G.distanceBound x
  have rank := G.rankLower flat c
  have cap := G.adjacencyRank93 flat conn odd (by omega)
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
  have seven := G.colorBound flat conn odd ha act
  have split := G.splitMiss flat ha (fun _ => 1)
  simp only [constantSum,Nat.mul_one] at split
  have res := G.width flat conn odd (G.blockCut flat ha)
  have nine := G.sharpWidth flat conn ha act 9 5
  omega

#print axioms degreeBands
#check residual16
#check degreeBands
end PC90318.Graph
