import Joint

namespace PC90318.Graph
open Walsh
variable {α : Type} (G : Graph α) [DecidableEq α]

theorem inactiveSize {x a b : α} (P : G.Profile x a b) :
    (G.inactive x).length + ((G.block x a).length + (G.block x b).length) = 16 := by
  have e := splitFilter (G.nbrs x) (fun _ => true) (fun i => decide (0 < G.codeg x i))
  rw [List.filter_eq_self.mpr (show ∀ i ∈ G.nbrs x, true = true by simp)] at e
  simp at e
  have h := P.cover.2.2
  simp at h
  have d := P.degree
  unfold deg at d
  unfold inactive;omega

theorem partitionBit {x a b : α} (P : G.Profile x a b) {y : α} (my : y ∈ G.nbrs x) :
    (decide (y ∈ G.block x a)).toNat + (decide (y ∈ G.block x b)).toNat +
      (decide (y ∈ G.inactive x)).toNat = 1 := by
  have h := P.cover.2.1 y my
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at h
  rw [h];by_cases c : 0 < G.codeg x y <;> simp [inactive,my,c]

theorem load {R : List α} (nd : R.Nodup) {L : List α} (sub : R ⊆ L) (nu : L.Nodup) (c : α) :
    G.hits R c = total L (fun i => (decide (i ∈ R) && G.adj i c).toNat) := by
  simp only [← crossFilter L (fun i => decide (i ∈ R)) (fun i => G.adj i c)]
  let K := L.filter (fun i => decide (i ∈ R))
  have eq (S T : List α) (ms : S.Nodup) (le : S ⊆ T) :
      G.hits S c ≤ G.hits T c := by
    unfold hits
    rw [← filterSum _ (fun y => G.adj y c),← filterSum _ (fun y => G.adj y c)]
    apply sizeMono _ _ (ms.sublist List.filter_sublist)
    intro i mi;obtain ⟨m,h⟩ := List.mem_filter.mp mi
    exact List.mem_filter.mpr ⟨le m,h⟩
  apply Nat.le_antisymm (eq R K nd (by
    intro i m;exact List.mem_filter.mpr ⟨sub m,by simp [m]⟩))
  exact eq K R (nu.sublist List.filter_sublist) (by
    intro i m;exact of_decide_eq_true (List.mem_filter.mp m).2)

theorem loadSum {x a b : α} (P : G.Profile x a b) (c : α) :
    G.hits (G.block x a) c + G.hits (G.block x b) c + G.hits (G.inactive x) c =
      G.codeg x c := by
  have e (q : α → Bool) := G.load (R := (G.nbrs x).filter q)
    ((G.nbrUnique x).sublist List.filter_sublist) List.filter_sublist.subset (G.nbrUnique x) c
  rw [← G.hitsNbr,block,block,inactive,e,e,e,← total_add,← total_add]
  apply totalEq;intro i mi
  cases h : G.adj i c with
  | false => simp
  | true => simp only [Bool.and_true,Bool.toNat_true];exact G.partitionBit P mi

theorem pureExists (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b : α} (P : G.Profile x a b) :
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

theorem pureExclusive (flat : G.Flat) {x c d : α} (ec : G.ext x c) (ed : G.ext x d)
    (ne : c ≠ d) : ∃ i ∈ G.nbrs x, G.adj i c ∧ G.adj i d = false := by
  apply Classical.byContradiction;intro no
  have h := G.overlap flat ec.1 ed.1 ne
  dsimp only at h
  have eq : total (G.nbrs x) (fun z => (G.adj c z && G.adj d z).toNat) = G.codeg x c := by
    rw [← G.hitsNbr];apply totalEq;intro i mi
    rw [G.sym c i,G.sym d i]
    cases r : G.adj i c <;> cases s : G.adj i d <;> try rfl
    exact False.elim (no ⟨i,mi,r,s⟩)
  rw [eq] at h
  have := flat.1 x c ec.1.symm
  have := ec.2.2;omega


theorem inactiveMissing {x a b : α} (P : G.Profile x a b) {y : α} (m : y ∈ G.inactive x) :
    y ∉ G.block x a ∧ y ∉ G.block x b := by
  have t := G.partitionBit P (List.mem_filter.mp m).1
  simp [m] at t
  exact t

theorem inactiveTotal {x a b : α} (P : G.Profile x a b)
    (flat : G.Flat) (conn : G.Connected) :
    total (G.exterior x) (G.hits (G.inactive x)) = (G.inactive x).length * 15 := by
  unfold hits
  rw [swapTotal (G.exterior x) (G.inactive x) (fun c y => (G.adj y c).toNat),← constantSum]
  apply totalEq;intro i mi
  obtain ⟨m,h⟩ := List.mem_filter.mp mi
  simp at h
  have t := G.outerCount (G.memNbr.mp m)
  rw [← G.regular flat conn x i,P.degree] at t
  omega

theorem fourLoads (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b : α} (P : G.Profile x a b) (two : (G.inactive x).length = 2) :
    (G.both x a b).length ≤ 15 ∧ ∀ c ∈ G.both x a b, G.hits (G.inactive x) c = 0 := by
  obtain ⟨c,mc,ac,bc⟩ := G.pureExists flat conn odd P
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
    have := G.loadSum P d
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
  rw [total_add,total_add,← n,G.inactiveTotal P flat conn,constantSum,countOne (G.exterior x)
    (G.unique.sublist List.filter_sublist) c] at sum
  simp [mc,two] at sum
  have := G.distanceBound x
  have := P.degree
  have := P.small
  omega

#print axioms fourLoads



theorem absentLabel (flat : G.Flat) {x b d : α} (hb : G.adj x b) (act : 0 < G.codeg x b)
    (ed : G.ext x d) : ∃ z ∈ G.block x b, G.adj z d = false := by
  apply Classical.byContradiction;intro no
  have e : G.hits (G.block x b) d = (G.block x b).length := by
    unfold hits
    rw [totalEq (g := fun _ => 1) (by
      intro y my
      cases h : G.adj y d with
      | true => rfl
      | false => exact False.elim (no ⟨y,my,h⟩)),constantSum,Nat.mul_one]
  have := G.partialHit flat hb act ed
  omega

theorem excludeFour (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b : α} (P : G.Profile x a b) (two : (G.inactive x).length = 2) : False := by
  obtain ⟨ub,zero⟩ := G.fourLoads flat conn odd P two
  obtain ⟨F,flag,len,ann⟩ := G.stacked flat conn odd P.ha P.hb P.ne
  have e := G.inactiveSize P
  have nd : (G.both x a b).Nodup :=
    ((G.unique.sublist List.filter_sublist).sublist List.filter_sublist).sublist List.filter_sublist
  have le := triBound nd flag
  have big : 4 < (G.both x a b).length := by omega
  suffices F.length + 3 ≤ (G.both x a b).length by omega
  apply extraThree nd big flag
  intro i mi j mj ne
  have ext (c) (mc : c ∈ G.both x a b) : G.ext x c :=
    G.memExt.mp (List.mem_filter.mp (List.mem_filter.mp mc).1).1
  obtain ⟨k,mk,ki,kj⟩ := G.pureExclusive flat (ext i mi) (ext j mj) ne
  have nk : k ∉ G.inactive x := by
    intro m
    have : 0 < G.hits (G.inactive x) i := G.hitsPos.mpr ⟨k,m,ki⟩
    rw [zero i mi] at this;omega
  by_cases ka : k ∈ G.block x a
  · obtain ⟨y,my,yj⟩ := G.absentLabel flat P.hb P.actB (ext j mj)
    exact ⟨_,by show G.productRow y k i ≠ G.productRow y k j
                simp [productRow,ki,kj,yj],ann y my k ka⟩
  have kb : k ∈ G.block x b := by
    have := G.partitionBit P mk
    by_cases h : k ∈ G.block x b
    · exact h
    simp [ka,nk,h] at this
  obtain ⟨z,mz,zj⟩ := G.absentLabel flat P.ha P.actA (ext j mj)
  exact ⟨G.productRow k z,by simp [productRow,ki,kj,zj],ann k kb z mz⟩

theorem onlySix (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b : α} (P : G.Profile x a b) :
    (G.block x a).length = 5 ∧ (G.block x b).length = 7 ∧
    (G.inactive x).length = 4 ∧ 8 ≤ (G.missed x (G.block x a)).length ∧
    (G.missed x (G.block x a)).length ≤ 9 ∧ 43 ≤ (G.exterior x).length ∧ G.V.length = 61 := by
  have := G.inactiveSize P
  rcases G.shapes flat conn odd P with h|⟨a5,b7,m⟩
  · exact False.elim (G.excludeFour flat conn odd P (by omega))
  exact ⟨a5,b7,by omega,m⟩

theorem degreeSixteen61 (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (base : α) (high : 16 ≤ G.deg base) : 61 ≤ G.V.length := by
  by_cases small : G.V.length ≤ 61
  · obtain ⟨x,a,b,P⟩ := G.getProfile flat conn odd base high small
    have := G.onlySix flat conn odd P
    omega
  omega

#print axioms excludeFour
#print axioms onlySix
#print axioms degreeSixteen61
end PC90318.Graph

