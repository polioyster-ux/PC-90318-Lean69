import Blocks

namespace PC90318.Graph
open Walsh
variable {α : Type} (G : Graph α) [DecidableEq α]

omit [DecidableEq α] in
theorem filterSum (L : List α) (p : α → Bool) :
    (L.filter p).length = total L (fun i => (p i).toNat) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    unfold total at *
    cases h : p i <;> simp [h,ih,Nat.add_comm]

theorem innerRestrict (flat : G.Flat) {x a y i : α} (ha : G.adj x a)
    (my : y ∈ G.block x a) (xi : G.adj x i) (yi : G.adj y i) (f : α → Bool) :
    total (G.block x a) (fun z => (G.adj i z && f z).toNat) =
    total (G.nbrs x) (fun z => (G.adj i z && f z).toNat) := by
  obtain ⟨ny,ly⟩ := List.mem_filter.mp my
  unfold block
  rw [crossFilter _ _ (fun z => G.adj i z && f z)]
  apply totalEq; intro z mz
  cases h : G.adj i z with
  | false => simp
  | true =>
    rw [G.sym] at h
    rw [G.sameColumn flat ha (G.memNbr.mp mz) (G.memNbr.mp ny) xi h yi,ly]
    simp

theorem innerBound (flat : G.Flat) {x a y : α} (ha : G.adj x a)
    (my : y ∈ G.block x a) :
    1 + G.codeg x y ≤ (G.block x a).length := by
  have xy := G.memNbr.mp (List.mem_filter.mp my).1
  have hyx : G.adj y x := by rw [G.sym]; exact xy
  have len : ((G.nbrs x).filter (G.adj y)).length = G.codeg x y := by
    rw [filterSum,G.sumNbr]; rfl
  have nd : (G.block x a).Nodup := (G.nbrUnique x).sublist List.filter_sublist
  rw [removeLength _ y nd my,← len]
  apply Nat.add_le_add_left
  apply dualBound _ _ ((G.nbrUnique x).sublist List.filter_sublist) G.adj G.adj
  intro i hi j hj
  obtain ⟨mi,yi⟩ := List.mem_filter.mp hi
  obtain ⟨mj,yj⟩ := List.mem_filter.mp hj
  have hi := G.memNbr.mp mi
  have hj := G.memNbr.mp mj
  have xi : x ≠ i := by intro e; subst i; simp [G.loopless] at hi
  have xj : x ≠ j := by intro e; subst j; simp [G.loopless] at hj
  have iy : G.adj i y := by rw [G.sym]; exact yi
  have jy : G.adj j y := by rw [G.sym]; exact yj
  have eq := splitPoint _ y nd my (fun z => (G.adj i z && G.adj j z).toNat)
  rw [G.innerRestrict flat ha my hi yi (G.adj j),G.sumNbr x (fun z => G.adj i z && G.adj j z)] at eq
  unfold ip
  by_cases same : i = j
  · subst j
    have e := flat.1 x i xi
    simp [codeg] at e
    simp [iy] at eq
    simp
    omega
  · have e := G.oddTriple flat y i j x yi yj hyx same xi xj
    simp only [triple, Bool.and_assoc] at e
    simp [iy,jy] at eq
    simp [same]
    omega

theorem partialHit (flat : G.Flat) {x a b : α} (ha : G.adj x a)
    (act : 0 < G.codeg x a) (eb : G.ext x b) :
    G.hits (G.block x a) b < (G.block x a).length := by
  by_cases all : ∀ z ∈ G.block x a, G.adj z b
  · have ma := G.selfLink flat x a ha
    obtain ⟨i,_,h⟩ := (positiveBit G.V (fun z => G.adj x z && G.adj a z)).mp act
    obtain ⟨xi,ai⟩ := Bool.and_eq_true _ _ |>.mp h
    have xi' : x ≠ i := by intro e; subst i; simp [G.loopless] at xi
    have ib : i ≠ b := by intro e; subst i; rw [eb.2.1] at xi; contradiction
    have odd := G.oddTriple flat a i b x ai (all a ma)
      (by rw [G.sym];exact ha) ib xi' (Ne.symm eb.1)
    have e := G.innerRestrict flat ha ma xi ai (G.adj b)
    rw [G.sumNbr x (fun z => G.adj i z && G.adj b z)] at e
    have t : total (G.block x a) (fun z => (G.adj i z && G.adj b z).toNat) =
        G.hits (G.block x a) i := by
      apply totalEq; intro z mz
      rw [G.sym b z,all z mz,G.sym i z];simp
    rw [t] at e
    have even : G.hits (G.block x a) i % 2 = 0 := G.blockZero flat ha i (G.memNbr.mpr xi)
    rw [e] at even
    simp only [triple,Bool.and_assoc] at odd
    omega
  · unfold hits
    rw [← filterSum _ (fun z => G.adj z b)]
    have le := List.length_filter_le (fun z => G.adj z b) (G.block x a)
    exact Nat.lt_of_le_of_ne le (fun eq => all (List.filter_eq_self.mp
      (List.Sublist.eq_of_length List.filter_sublist eq)))

#print axioms partialHit


omit [DecidableEq α] in
theorem sumFiltered (L : List α) (p : α → Bool) (f : α → Nat) :
    total (L.filter p) f = total L (fun i => if p i then f i else 0) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    unfold total at *
    cases h : p i <;> simp [h,ih]

theorem outerCount {x y : α} (hy : G.adj x y) :
    G.deg y = 1 + G.codeg x y + total (G.exterior x) (fun b => (G.adj y b).toNat) := by
  have one := countOne G.V G.unique x
  simp [G.complete] at one
  rw [G.degTotal,← one,exterior,sumFiltered,codeg,← total_add,← total_add]
  apply totalEq; intro b _
  by_cases eq : b = x
  · subst b; rw [G.sym y x]; simp [hy,G.loopless]
  cases h : G.adj y b with
  | false => simp [eq]
  | true =>
    have p : 0 < G.codeg x b := (positiveBit G.V
      (fun z => G.adj x z && G.adj b z)).mpr
      ⟨y,G.complete y,by rw [G.sym b y];simp [hy,h]⟩
    cases G.adj x b <;> simp [eq,p]

omit [DecidableEq α] in
theorem sumLe (L : List α) (f g : α → Nat) (h : ∀ i ∈ L, f i ≤ g i) :
    total L f ≤ total L g := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons i L ih =>
    exact Nat.add_le_add (h i (by simp)) (ih (fun j m => h j (by simp [m])))

theorem touchBound (flat : G.Flat) (conn : G.Connected) {x a : α} (ha : G.adj x a) :
    let R := G.block x a
    R.length * G.deg x ≤ R.length * R.length + total (G.exterior x) (G.hits R) := by
  intro R
  rw [← constantSum,← constantSum]
  unfold hits
  rw [swapTotal (G.exterior x) R (fun b y => (G.adj y b).toNat),← total_add]
  apply sumLe; intro y my
  have h := G.outerCount (G.memNbr.mp (List.mem_filter.mp my).1)
  have t := G.innerBound flat ha my
  rw [G.regular flat conn x y]
  rw [h]
  exact Nat.add_le_add_right t _



theorem threeBound (flat : G.Flat) (conn : G.Connected) {x a : α} (ha : G.adj x a)
    (act : 0 < G.codeg x a) (size : (G.block x a).length = 3) :
    (G.missed x (G.block x a)).length + 3 * G.deg x ≤ (G.exterior x).length + 9 := by
  let R := G.block x a
  have bound : (G.missed x R).length + total (G.exterior x) (G.hits R) ≤
      (G.exterior x).length := by
    unfold missed
    rw [filterSum,← total_add]
    refine Nat.le_trans (sumLe _ _ (fun _ => 1) ?_) (by simp [constantSum])
    intro b mb
    by_cases h : G.hits R b = 0
    · simp [h]
    · have p := G.partialHit flat ha act (G.memExt.mp mb)
      have t := G.oddHit flat ha (G.memExt.mp mb)
      change G.hits R b < _ at p
      change 0 < G.hits R b → G.hits R b % 2 = 1 at t
      simp [h]; omega
  have t := G.touchBound flat conn ha
  dsimp only at t
  rw [size] at t
  unfold R at bound
  omega

#print axioms threeBound
structure OpenEstimates (r t q a d m : Nat) where
  cut : d ≤ 2*r → q ≥ 3
  five : 0 < q → a = 5 → m + 3*r ≤ d + 13
  missing : q ≥ 2 → Missing (q + (r-t)) m
  four : q + (r-t) = 4 → q = 2 → Four a (t-a) d
  six : ∀ h : q ≥ 2, r = 16 → q + (r-t) = 6 → q = 2 → a = 5 → t-a = 7 →
    Six m (missing h).s


theorem reductionSmall (flat : G.Flat) (conn : G.Connected)
    (odd : G.V.length % 2 = 1) (base : α)
    (degree : 16 ≤ G.deg base)
    (data : ∀ x L, G.Cover x (fun y => decide (0 < G.codeg x y)) L →
       ∀ R ∈ L, (∀ T ∈ L, R.length ≤ T.length) → G.V.length ≤ 61 →
       Nonempty (OpenEstimates (G.deg x) L.flatten.length L.length R.length
          (G.exterior x).length (G.missed x R).length)) : 63 ≤ G.V.length := by
  apply G.reductionBlocks flat conn odd base degree
  intro x L cover R hR least small
  obtain ⟨w⟩ := data x L cover R hR least small
  obtain ⟨a,ma,act,rfl⟩ := cover.1 R hR
  exact ⟨⟨w.cut,fun _ => G.threeBound flat conn (G.memNbr.mp ma) act,
    w.five,w.missing,w.four,w.six⟩⟩

#print axioms reductionSmall

theorem degreeCap (flat : G.Flat) (conn : G.Connected)
    (odd : G.V.length % 2 = 1) (small : G.V.length ≤ 61) (x : α) : G.deg x ≤ 24 := by
  obtain ⟨y,L,cover,_⟩ := G.blockSelection flat odd
  have reg := G.regular flat conn x y
  have mul := G.degreeFour flat conn odd x
  by_cases pos : 0 < G.deg y
  · have := G.fourBlocks flat conn odd pos cover
    have := G.degreePlusBlocks flat conn odd small cover
    omega
  · omega

theorem largeDegree63 (flat : G.Flat) (conn : G.Connected)
    (odd : G.V.length % 2 = 1) (x : α) (high : 28 ≤ G.deg x) : 63 ≤ G.V.length := by
  by_cases small : G.V.length ≤ 61
  · have := G.degreeCap flat conn odd small x
    omega
  · omega

theorem noThree (flat : G.Flat) (conn : G.Connected)
    (odd : G.V.length % 2 = 1) (small : G.V.length ≤ 61)
    {x a : α} (high : 20 ≤ G.deg x) (ha : G.adj x a) (act : 0 < G.codeg x a) :
    5 ≤ (G.block x a).length := by
  have := G.blockOdd flat x a ha
  have := G.blockLarge flat ha act
  by_cases h : (G.block x a).length = 3
  · have := G.threeBound flat conn ha act h
    have := G.distanceBound x
    have := G.missedPos flat conn odd ha
    omega
  · omega

#print axioms largeDegree63
#print axioms noThree
end PC90318.Graph


