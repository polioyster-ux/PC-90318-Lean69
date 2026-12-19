import Average

namespace PC90318.Graph
open Walsh
variable {α : Type} (G : Graph α) [DecidableEq α]

def supp (x b : α) := (G.nbrs x).filter (G.adj b)
def proj (x b : α) := mix G.adj (G.supp x b)

omit [DecidableEq α] in
theorem suppLength (x b : α) : (G.supp x b).length = G.codeg x b := by
  rw [supp,filterSum,G.sumNbr];rfl

omit [DecidableEq α] in
theorem projEval (x b c : α) :
    (G.proj x b c).toNat = ip (G.nbrs x) (G.adj b) (G.adj c) := by
  rw [proj,mixEval,supp,crossFilter _ _ (fun y => G.adj y c)]
  unfold ip
  congr 1;apply totalEq;intro i _;rw [G.sym i c]

theorem projSelf (flat : G.Flat) {x b : α} (eb : G.ext x b) : G.proj x b b = false := by
  have e := G.projEval x b b
  simp only [ip,Bool.and_self] at e
  rw [G.sumNbr x (G.adj b)] at e
  have h := flat.1 x b eb.1.symm
  unfold codeg at h
  rw [h] at e;simpa using e

theorem multSum {x b : α} {R : List α} (r : G.OddCut x R) :
    total (G.supp x b) (multiplicity R) = G.hits R b := by
  unfold multiplicity
  rw [swapTotal (G.supp x b) R (fun i j => (decide (j = i)).toNat)]
  apply totalEq;intro i mi
  have nd : (G.supp x b).Nodup := (G.nbrUnique x).sublist List.filter_sublist
  rw [totalEq (g := fun j => (decide (j = i)).toNat) (by intro j _;simp [eq_comm]),
    countOne _ nd i,G.sym i b]
  simp [supp,r.inside mi]

theorem projection (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x b y : α} {R : List α} (r : G.OddCut x R) (eb : G.ext x b) (hy : G.adj x y) :
    ip (G.selected x R) (G.proj x b) (G.adj y) =
      ((G.adj y b).toNat + (mix G.adj R b).toNat) % 2 := by
  have nd : (G.supp x b).Nodup := (G.nbrUnique x).sublist List.filter_sublist
  rw [proj,mixIP]
  have e : total (G.supp x b) (fun i => ip (G.selected x R) (G.adj i) (G.adj y)) % 2 =
      total (G.supp x b) (fun i => (decide (i = y)).toNat +
        multiplicity R i + multiplicity R y) % 2 := by
    apply modEq;intro i mi
    rw [G.cutGram flat conn odd r (G.memNbr.mp (List.mem_filter.mp mi).1) hy]
    omega
  rw [e,total_add,total_add,countOne _ nd y,G.multSum r,constantSum,G.suppLength,mixEval]
  have bit : (decide (y ∈ G.supp x b)).toNat = (G.adj y b).toNat := by
    rw [G.sym y b];simp [supp,G.memNbr.mpr hy]
  rw [bit]
  have ev : (G.codeg x b * multiplicity R y) % 2 = 0 := by
    rw [Nat.mul_mod,flat.1 _ _ eb.1.symm];simp
  unfold hits
  omega

#print axioms projection

theorem cutKernel (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a : α} {R : List α} (r : G.OddCut x R) (ha : G.adj x a)
    (k : Vec α) (orth : ∀ i ∈ G.nbrs x, ip (G.selected x R) k (G.adj i) = 0)
    {d : α} (md : d ∈ G.selected x R) (hd : k d) :
    G.deg x ≤ (G.selected x R).length := by
  let L := G.selected x R
  have nd : L.Nodup := (G.unique.sublist List.filter_sublist).sublist List.filter_sublist
  let U := fun i z => G.dualRow R a i z ^^ (G.dualRow R a i d && k z)
  unfold deg
  rw [removeLength _ a (G.nbrUnique x) (G.memNbr.mpr ha),removeLength _ d nd md]
  apply Nat.add_le_add_left
  apply dualBound _ _ ((G.nbrUnique x).sublist List.filter_sublist) U G.adj
  intro i mi j mj
  obtain ⟨nj,n⟩ := List.mem_filter.mp mj
  have z : U i d = false := by simp [U,hd]
  have drop : ip L (U i) (G.adj j) = ip (L.filter (· != d)) (U i) (G.adj j) := by
    unfold ip
    rw [splitPoint L d nd md,z];simp
  rw [← drop]
  have h := G.cutDual flat conn odd r ha (G.memNbr.mp (List.mem_filter.mp mi).1)
    (G.memNbr.mp nj) (by intro e;subst j;simp at n)
  unfold U L
  cases t : G.dualRow R a i d with
  | false => simpa using h
  | true =>
    simp only [Bool.true_and]
    rw [ipAdd,h,orth j nj]
    cases decide (i = j) <;> rfl

theorem widePair (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b d : α} {R : List α} (r : G.OddCut x R) (ha : G.adj x a)
    (mb : b ∈ G.selected x R) (md : d ∈ G.selected x R) (ne : d ≠ b)
    (dis : G.proj x b d = false) :
    G.deg x + 3 ≤ (G.selected x R).length := by
  let k := fun z => (G.proj x b z ^^ true) ^^ decide (z = b)
  have orth : ∀ i ∈ G.nbrs x, ip (G.selected x R) k (G.adj i) = 0 := by
    intro i mi
    obtain ⟨e,h⟩ := List.mem_filter.mp mb
    have nd : (G.selected x R).Nodup :=
      (G.unique.sublist List.filter_sublist).sublist List.filter_sublist
    have delta : ip (G.selected x R) (fun z => decide (z = b)) (G.adj i) =
        (G.adj i b).toNat % 2 := by
      unfold ip
      rw [splitPoint _ b nd mb]
      rw [totalEq (L := (G.selected x R).filter (· != b)) (g := fun _ => 0) (by
        intro j mj
        have nj : j ≠ b := by simpa using (List.mem_filter.mp mj).2
        simp [nj])]
      simp [constantSum]
    have row : ip (G.selected x R) (fun _ => true) (G.adj i) = 1 := by
      simp only [ip,Bool.true_and]
      exact G.cutRow flat conn odd r (G.memNbr.mp mi)
    unfold k
    rw [ipAdd,ipAdd,delta,row,G.projection flat conn odd r (G.memExt.mp e) (G.memNbr.mp mi),h]
    cases G.adj i b <;> rfl
  have := G.cutKernel flat conn odd r ha k orth md (by simp [k,ne,dis])
  have := G.cutResidue flat conn odd r
  have := G.degreeFour flat conn odd x
  omega
#print axioms widePair

theorem partner (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x b y : α} {R : List α} (r : G.OddCut x R) (eb : G.ext x b) (hy : G.adj x y)
    (miss : mix G.adj R b = false) (yb : G.adj y b = false) :
    ∃ d ∈ G.selected x R, G.adj y d ∧ G.proj x b d = false := by
  apply Classical.byContradiction;intro no
  have e : ip (G.selected x R) (G.proj x b) (G.adj y) =
      wt (G.selected x R) (G.adj y) % 2 := by
    unfold ip wt
    congr 1;apply totalEq;intro i mi
    cases t : G.adj y i with
    | false => simp
    | true =>
      cases h : G.proj x b i with
      | false => exact False.elim (no ⟨i,mi,t,h⟩)
      | true => rfl
  rw [G.cutRow flat conn odd r hy,G.projection flat conn odd r eb hy,yb,miss] at e
  contradiction

theorem blockPair (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a : α} {U T : List α} (ha : G.adj x a) (act : 0 < G.codeg x a)
    (u : G.OddCut x U) (t : G.OddCut x T)
    (su : ∀ i ∈ U, i ∉ G.block x a) (st : ∀ i ∈ T, i ∉ G.block x a)
    (ut : ∀ i ∈ U, i ∉ T) :
    ∃ b d, b ∈ G.selected x (G.block x a) ∧ d ∈ G.selected x (G.block x a) ∧
      d ≠ b ∧ G.proj x b d = false ∧ mix G.adj U b = false ∧ mix G.adj T b = false ∧ mix G.adj U d := by
  obtain ⟨b,mb,ub,tb⟩ := G.missesTwo flat conn odd (G.blockCut flat ha) u t su st ut
  have eb := G.memExt.mp (List.mem_filter.mp mb).1
  have ex : ∃ y ∈ G.block x a, G.adj y b = false := by
    apply Classical.byContradiction;intro no
    have e : G.hits (G.block x a) b = (G.block x a).length := by
      unfold hits
      rw [totalEq (g := fun _ => 1) (by
        intro y my
        cases h : G.adj y b with
        | true => rfl
        | false => exact False.elim (no ⟨y,my,h⟩)),constantSum,Nat.mul_one]
    have := G.partialHit flat ha act eb
    omega
  obtain ⟨y,my,yb⟩ := ex
  obtain ⟨d,md,yd,dis⟩ := G.partner flat conn odd u eb
    (G.memNbr.mp (List.mem_filter.mp my).1) ub yb
  have ne : d ≠ b := by intro h;subst d;rw [yb] at yd;contradiction
  have extd := (List.mem_filter.mp md).1
  have p := G.oddHit flat ha (G.memExt.mp extd) (G.hitsPos.mpr ⟨y,my,yd⟩)
  have e := mixEval G.adj (G.block x a) d
  unfold hits at p
  rw [p] at e
  exact ⟨b,d,mb,List.mem_filter.mpr ⟨extd,by simpa using e⟩,ne,dis,ub,tb,(List.mem_filter.mp md).2⟩

#print axioms blockPair
end PC90318.Graph

