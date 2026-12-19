import RankLower

namespace PC90318.Graph
open Walsh
variable {α : Type} (G : Graph α)

theorem modEq {L : List α} {f g : α → Nat}
    (h : ∀ i ∈ L, f i % 2 = g i % 2) : total L f % 2 = total L g % 2 := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    have e := h i (by simp)
    have t := ih (fun j m => h j (by simp [m]))
    change (f i + total L f) % 2 = (g i + total L g) % 2
    omega

def hits (R : List α) (z : α) := total R (fun y => (G.adj y z).toNat)
def ext (x b : α) := b ≠ x ∧ G.adj x b = false ∧ 0 < G.codeg x b

theorem hitsPos {R : List α} {z : α} : 0 < G.hits R z ↔ ∃ y ∈ R, G.adj y z :=
  positiveBit R (fun y => G.adj y z)

theorem hitsNbr (x z : α) : G.hits (G.nbrs x) z = G.codeg x z := by
  unfold hits
  rw [totalEq (g := fun y => (G.adj z y).toNat) (by intro y _;rw [G.sym y z])]
  exact G.sumNbr x (G.adj z)

theorem hitsSelf (z : α) (R : List α) (sub : R ⊆ G.nbrs z) :
    G.hits R z = R.length := by
  unfold hits
  rw [totalEq (g := fun _ => 1) (by
    intro i m;rw [G.sym i z,G.memNbr.mp (sub m)];rfl),constantSum,Nat.mul_one]

theorem tripleSwap (R : List α) (w v : α) :
    total R (fun y => G.triple v y w) =
    total (G.nbrs w) (fun j => if G.adj v j then G.hits R j else 0) := by
  have e : ∀ y, G.triple v y w =
      total (G.nbrs w) (fun j => (G.adj v j && G.adj y j).toNat) := by
    intro y
    rw [G.tripleIP]
    apply totalEq;intro i _;rw [Bool.and_comm]
  rw [totalEq (g := fun y => total (G.nbrs w)
    (fun j => (G.adj v j && G.adj y j).toNat)) (fun y _ => e y)]
  rw [swapTotal R (G.nbrs w) (fun y j => (G.adj v j && G.adj y j).toNat)]
  apply totalEq
  intro j _
  cases G.adj v j <;> simp [hits,constantSum]

variable [DecidableEq α]

theorem sumTest {x w v : α} (non : G.adj x w = false) (hv : G.adj x v)
    (R : List α) (nd : R.Nodup)
    (par : ∀ j ∈ G.nbrs w, G.adj v j → G.hits R j % 2 = 1) :
    total R (fun y => G.test x y w v) % 2 =
    ((decide (v ∈ R)).toNat + G.codeg w v) % 2 := by
  have ne : v ≠ w := by intro e; subst v; simp [non] at hv
  have h : total R (fun y => G.test x y w v) % 2 =
      total R (fun y => (decide (y=v)).toNat + G.triple v y w) % 2 := by
    apply modEq; intro y _
    simp [test,ne,non,eq_comm]
  rw [h,total_add,countOne R nd v,G.tripleSwap]
  have e : total (G.nbrs w) (fun j => if G.adj v j then G.hits R j else 0) % 2 =
      total (G.nbrs w) (fun j => (G.adj v j).toNat) % 2 := by
    apply modEq
    intro j m
    cases t : G.adj v j with
    | false => rfl
    | true => simpa using par j m t
  rw [G.sumNbr w (G.adj v)] at e
  unfold codeg
  omega

theorem linkClass (flat : G.Flat) {x a v y : α} (ha : G.adj x a)
    (hv : G.adj x v) (hy : G.adj x y) (m : v ∈ G.block x a) :
    G.test x y x v = (decide (y ∈ G.block x a)).toNat := by
  have self (j) (hj : G.adj x j) := (List.mem_filter.mp (G.selfLink flat x j hj)).2
  have sym (i j) (hi : G.adj x i) (hj : G.adj x j)
      (l : G.link x i j) : G.link x j i := by
    by_cases ne : i = j
    · subst j; exact self i hi
    obtain ⟨k,mk,ik,jk⟩ := G.shared hj ne l
    exact (G.sameColumn flat hj hi hj (G.memNbr.mp mk) ik jk).trans (self j hj)
  have e : G.link x y v = G.link x y a := by
    by_cases ne : a = v
    · subst v; rfl
    obtain ⟨k,mk,ak,vk⟩ := G.shared hv ne (List.mem_filter.mp m).2
    exact G.sameColumn flat hy hv ha (G.memNbr.mp mk) vk ak
  have eq : G.test x y x v = 1 ↔ y ∈ G.block x a := by
    constructor
    · intro t
      have l : G.link x y v := by simp [link,t]
      rw [e] at l
      exact List.mem_filter.mpr ⟨G.memNbr.mpr hy,sym y a hy ha l⟩
    · intro h
      have l := sym a y ha hy (List.mem_filter.mp h).2
      rw [← e] at l
      exact of_decide_eq_true l
  have b : G.test x y x v < 2 := Nat.mod_lt _ (by decide)
  by_cases t : y ∈ G.block x a
  · simp [eq.mpr t,t]
  · have := mt eq.mp t; simp [t];omega

omit [DecidableEq α] in
theorem crossFilter (L : List α) (p q : α → Bool) :
    total (L.filter p) (fun y => (q y).toNat) =
    total L (fun y => (p y && q y).toNat) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    unfold total at *
    cases h : p a <;> simp [h,ih]

theorem oddHit (flat : G.Flat) {x b a : α} (ha : G.adj x a)
    (extb : G.ext x b) (hit : 0 < G.hits (G.block x a) b) :
    G.hits (G.block x a) b % 2 = 1 := by
  obtain ⟨v,mv,vb⟩ := G.hitsPos.mp hit
  have xv := G.memNbr.mp (List.mem_filter.mp mv).1
  let R := (G.nbrs x).filter (fun y => G.adj y b)
  have mr : v ∈ R := List.mem_filter.mpr ⟨(List.mem_filter.mp mv).1,vb⟩
  have nd : R.Nodup := (G.nbrUnique x).sublist List.filter_sublist
  have par : ∀ j ∈ G.nbrs x, G.adj v j → G.hits R j % 2 = 1 := by
    intro j mj vj
    have xj := G.memNbr.mp mj
    have ne : x ≠ j := by intro e; subst j; simp [G.loopless] at xj
    have bj : b ≠ j := by intro e; subst j; rw [extb.2.1] at xj; contradiction
    have eq : G.hits R j = G.triple x b j := by
      unfold hits R
      rw [crossFilter _ (fun y => G.adj y b) (fun y => G.adj y j),
        G.sumNbr x (fun y => G.adj y b && G.adj y j)]
      unfold triple
      apply totalEq;intro i _
      rw [G.sym i b,G.sym i j,Bool.and_assoc]
    rw [eq]
    exact G.oddTriple flat v b j x vb vj (by rw [G.sym];exact xv)
      bj (Ne.symm extb.1) ne
  have e := G.sumTest (G.loopless x) xv R nd par
  have eq : total R (fun y => G.test x y x v) = G.hits (G.block x a) b := by
    rw [totalEq (g := fun y => (G.link x a y).toNat) (by
      intro y my
      have hy := (List.mem_filter.mp my).1
      rw [G.linkClass flat ha xv (G.memNbr.mp hy) mv]
      simp [block,hy])]
    unfold hits R block
    rw [crossFilter _ _ (G.link x a),crossFilter _ _ (fun y => G.adj y b)]
    apply totalEq;intro i _;rw [Bool.and_comm]
  have ne : x ≠ v := by intro h;subst v;simp [G.loopless] at xv
  have hp := flat.1 _ _ ne
  rw [eq] at e
  simp [mr] at e
  omega

-- If all distance-two vertices touch the same block, no edge can
-- leave the two-ball. This avoids a separate layer-three classification.
theorem closedBall (flat : G.Flat) {x a : α}
    (all : ∀ b, G.ext x b → G.hits (G.block x a) b % 2 = 1)
    {b w : α} (eb : G.ext x b) (bw : G.adj b w)
    (nw : G.adj x w = false) : 0 < G.codeg x w := by
  by_cases pos : 0 < G.codeg x w
  · exact pos
  let R := G.block x a
  have sub : R ⊆ G.nbrs x := fun _ h => (List.mem_filter.mp h).1
  have nd : R.Nodup := (G.nbrUnique x).sublist List.filter_sublist
  have e (v) (xv : G.adj x v) :
      total R (fun y => G.test x y w v) % 2 = (decide (v ∈ R)).toNat := by
    have par : ∀ j ∈ G.nbrs w, G.adj v j → G.hits R j % 2 = 1 := by
      intro j mj vj
      have wj := G.memNbr.mp mj
      have jx : j ≠ x := by intro h;subst j;rw [G.sym,nw] at wj;contradiction
      have xj : G.adj x j = false := by
        cases h : G.adj x j with
        | false => rfl
        | true =>
          exact False.elim (pos ((positiveBit G.V (fun z => G.adj x z && G.adj w z)).mpr
            ⟨j,G.complete j,by simp [h,wj]⟩))
      apply all j
      exact ⟨jx,xj,(positiveBit G.V (fun z => G.adj x z && G.adj j z)).mpr
        ⟨v,G.complete v,by rw [G.sym j v];simp [xv,vj]⟩⟩
    rw [G.sumTest nw xv R nd par]
    have ne : w ≠ v := by intro h;subst v;rw [nw] at xv;contradiction
    have z := flat.1 w v ne
    cases decide (v ∈ R) <;> simp <;> omega
  have h : G.hits R b % 2 = 1 := all b eb
  obtain ⟨v,mv,vb⟩ := G.hitsPos.mp (show 0 < G.hits R b by omega)
  have xv := G.memNbr.mp (sub mv)
  have inside (y) (my : y ∈ G.nbrs x) (yb : G.adj y b) : y ∈ R := by
    have xy := G.memNbr.mp my
    have t : total R (fun z => G.test x z w v) = total R (fun z => G.test x z w y) := by
      apply totalEq; intro z mz
      exact flat.2 x z b w v y (G.memNbr.mp (sub mz)) bw xv
        (by rw [G.sym];exact vb) xy (by rw [G.sym];exact yb)
    have z := e v xv
    rw [t,e y xy] at z
    by_cases m : y ∈ R
    · exact m
    · simp [mv,m] at z
  have t : G.hits R b = G.hits (G.nbrs x) b := by
    unfold hits R block
    rw [crossFilter _ _ (fun y => G.adj y b)]
    apply totalEq; intro y my
    cases hy : G.adj y b with
    | false => simp
    | true => simp [(List.mem_filter.mp (inside y my hy)).2]
  rw [t,G.hitsNbr,flat.1 _ _ (Ne.symm eb.1)] at h
  contradiction


theorem misses (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a : α} (ha : G.adj x a) :
    ∃ b, G.ext x b ∧ G.hits (G.block x a) b = 0 := by
  apply Classical.byContradiction
  intro no
  have all : ∀ b, G.ext x b → G.hits (G.block x a) b % 2 = 1 := by
    intro b eb
    apply G.oddHit flat ha eb
    have ne : G.hits (G.block x a) b ≠ 0 := fun h => no ⟨b,eb,h⟩
    omega
  have near (b) : b = x ∨ G.adj x b ∨ G.ext x b := by
    induction conn x b with
    | refl => exact .inl rfl
    | @step i j _ ij ih =>
      by_cases eq : j = x
      · exact .inl eq
      cases h : G.adj x j with
      | true => exact .inr (.inl rfl)
      | false =>
        right; right
        refine ⟨eq,h,?_⟩
        rcases ih with rfl|xi|ei
        · rw [ij] at h; contradiction
        · exact (positiveBit G.V (fun z => G.adj x z && G.adj j z)).mpr
            ⟨i,G.complete i,by rw [G.sym j i];simp [xi,ij]⟩
        · exact G.closedBall flat all ei ij h
  let R := G.block x a
  have cols : ∀ j ∈ G.V, (G.hits R j + (G.adj x j).toNat) % 2 = 1 % 2 := by
    intro j _
    rcases near j with eq|h|e
    · subst j
      rw [G.hitsSelf x R (fun _ m => (List.mem_filter.mp m).1),G.loopless]
      exact (by simpa [R] using G.blockOdd flat x a ha)
    · have z : G.hits R j % 2 = 0 := G.blockZero flat ha j (G.memNbr.mpr h)
      rw [h];simp;omega
    · rw [e.2.1]; simpa [R] using all j e
  have parity := modEq (L := G.V) (f := fun j => G.hits R j + (G.adj x j).toNat)
    (g := fun _ => 1) cols
  rw [total_add,constantSum,Nat.mul_one,← G.degTotal] at parity
  have rows : total G.V (G.hits R) % 2 = 0 := by
    unfold hits
    rw [swapTotal G.V R (fun j y => (G.adj y j).toNat)]
    apply sumEven
    intro i _
    rw [← G.degTotal]
    have := G.degreeFour flat conn odd i
    omega
  have := G.degreeFour flat conn odd x
  omega

theorem inactiveBlock {x i : α} (flat : G.Flat) (m : i ∈ G.inactive x) :
    G.block x i = [i] := by
  obtain ⟨mi,ni⟩ := List.mem_filter.mp m
  have hi := G.memNbr.mp mi
  have uniq : ∀ y ∈ G.block x i, y = i := by
    intro y my
    by_cases ne : i = y
    · exact ne.symm
    obtain ⟨j,mj,ij,_⟩ := G.shared (G.memNbr.mp (List.mem_filter.mp my).1)
      ne (List.mem_filter.mp my).2
    have t : 0 < G.codeg x i := (positiveBit G.V
      (fun z => G.adj x z && G.adj i z)).mpr
        ⟨j,G.complete j,by simp [ij,G.memNbr.mp mj]⟩
    simp [t] at ni
  have mem := G.selfLink flat x i hi
  have nd : (G.block x i).Nodup := (G.nbrUnique x).sublist List.filter_sublist
  generalize G.block x i = L at *
  cases L with
  | nil => simp at mem
  | cons a L =>
    have eq := uniq a (by simp)
    subst a
    have e : L = [] := by
      by_cases h : L = []
      · exact h
      obtain ⟨y,my⟩ := List.exists_mem_of_ne_nil L h
      have hy := uniq y (by simp [my])
      subst y; exact False.elim ((List.nodup_cons.mp nd).1 my)
    rw [e]


theorem fullCover (flat : G.Flat) {x : α} {L : List (List α)}
    (cover : G.Cover x (fun y => decide (0 < G.codeg x y)) L) :
    ∃ B : List (List α), B.length = L.length + (G.deg x - L.flatten.length) ∧
      (∀ R ∈ B, ∃ a, G.adj x a ∧ R = G.block x a) ∧
      ∀ i, total B (fun R => (decide (i ∈ R)).toNat) = (G.adj x i).toNat := by
  let S := (G.inactive x).map (fun i => [i])
  have size : S.length = G.deg x - L.flatten.length := by
    have e := splitFilter (G.nbrs x) (fun _ => true) (fun i => decide (0 < G.codeg x i))
    rw [List.filter_eq_self.mpr (show ∀ i ∈ G.nbrs x, true = true by simp)] at e
    simp at e
    unfold S inactive deg
    rw [List.length_map,cover.2.2]
    omega
  have ok : ∀ R ∈ L, G.Good x R := by
    intro R m
    obtain ⟨a,ma,_,rfl⟩ := cover.1 R m
    have ha := G.memNbr.mp ma
    exact ⟨List.length_pos_of_mem (G.selfLink flat x a ha),
      (G.nbrUnique x).sublist List.filter_sublist,fun _ h => (List.mem_filter.mp h).1,
      G.blockZero flat ha⟩
  refine ⟨L ++ S,by rw [List.length_append,size],?_,?_⟩
  · intro R m
    rcases List.mem_append.mp m with h|h
    · obtain ⟨a,ma,_,e⟩ := cover.1 R h
      exact ⟨a,G.memNbr.mp ma,e⟩
    · obtain ⟨i,mi,rfl⟩ := List.mem_map.mp h
      exact ⟨i,G.memNbr.mp (List.mem_filter.mp mi).1,(G.inactiveBlock flat mi).symm⟩
  · intro i
    rw [totalAppend]
    have e : total S (fun R => (decide (i ∈ R)).toNat) =
        (decide (i ∈ G.inactive x)).toNat := by
      rw [← countOne (G.inactive x) ((G.nbrUnique x).sublist List.filter_sublist) i]
      unfold S total
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro y _
      simp [eq_comm]
    rw [e]
    by_cases h : i ∈ G.nbrs x
    · rw [cover.2.1 i h,G.memNbr.mp h]
      by_cases c : 0 < G.codeg x i <;> simp [inactive,h,c]
    · have nn : G.adj x i = false := by
        cases e : G.adj x i with
        | false => rfl
        | true => exact False.elim (h (G.memNbr.mpr e))
      have z : total L (fun R => (decide (i ∈ R)).toNat) = total L (fun _ => 0) := by
        apply totalEq
        intro R m
        have ne : i ∉ R := fun k => h ((ok R m).inside k)
        simp [ne]
      rw [z]
      simp [constantSum,inactive,h,nn]



theorem fourBlocks (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x : α} {L : List (List α)} (pos : 0 < G.deg x)
    (cover : G.Cover x (fun y => decide (0 < G.codeg x y)) L) :
    4 ≤ L.length + (G.deg x - L.flatten.length) := by
  obtain ⟨B,len,ok,cov⟩ := G.fullCover flat cover
  rw [← len]
  have even : B.length % 2 = 0 := by
    have est := sizeEstimates L 0 (by
      intro R m
      obtain ⟨a,ma,_,rfl⟩ := cover.1 R m
      exact ⟨G.blockOdd flat x a (G.memNbr.mp ma),Nat.zero_le _⟩)
    have tl : L.flatten.length ≤ G.deg x := by
      rw [cover.2.2]; exact List.length_filter_le _ _
    have := G.degreeFour flat conn odd x
    omega
  by_cases large : 4 ≤ B.length
  · exact large
  cases B with
  | nil =>
    obtain ⟨i,mi⟩ := List.exists_mem_of_ne_nil (G.nbrs x) (by
      intro e; simp [deg,e] at pos)
    simpa [total,G.memNbr.mp mi] using cov i
  | cons R B =>
    cases B with
    | nil => simp at even
    | cons T B =>
      have nil : B = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at large even
        omega
      subst B
      obtain ⟨a,ha,rfl⟩ := ok R (by simp)
      obtain ⟨c,hc,rfl⟩ := ok T (by simp)
      obtain ⟨b,eb,miss⟩ := G.misses flat conn odd ha
      have inside (y) (my : y ∈ G.nbrs x) (yb : G.adj y b) : y ∈ G.block x c := by
        by_cases m : y ∈ G.block x c
        · exact m
        have no : y ∉ G.block x a := by
          intro h
          have p := G.hitsPos.mpr ⟨y,h,yb⟩
          omega
        have := cov y
        simp [total,no,m,G.memNbr.mp my] at this
      have t : G.hits (G.block x c) b = G.codeg x b := by
        rw [← G.hitsNbr]
        unfold hits block
        rw [crossFilter _ _ (fun y => G.adj y b)]
        apply totalEq; intro y my
        cases hy : G.adj y b with
        | false => simp
        | true => simp [(List.mem_filter.mp (inside y my hy)).2]
      have h := G.oddHit flat hc eb (by rw [t];exact eb.2.2)
      rw [t,flat.1 _ _ (Ne.symm eb.1)] at h
      contradiction

#print axioms fourBlocks

def exterior (x : α) := G.V.filter (fun b =>
  decide (b ≠ x) && !G.adj x b && decide (0 < G.codeg x b))

theorem memExt {x b : α} : b ∈ G.exterior x ↔ G.ext x b := by
  simp [exterior,ext,G.complete,and_assoc]

theorem distanceBound (x : α) :
    1 + G.deg x + (G.exterior x).length ≤ G.V.length := by
  have nd : (x :: (G.nbrs x ++ G.exterior x)).Nodup := by
    rw [List.nodup_cons]
    unfold List.Nodup
    rw [List.pairwise_append]
    refine ⟨by simp [G.memNbr,G.memExt,ext,G.loopless],G.nbrUnique x,
      G.unique.sublist List.filter_sublist,?_⟩
    intro y my z m eq
    subst z
    have := (G.memExt.mp m).2.1
    rw [G.memNbr.mp my] at this
    contradiction
  have := sizeMono _ G.V nd (fun i _ => G.complete i)
  simp only [List.length_cons,List.length_append] at this
  unfold deg
  omega

def missed (x : α) (R : List α) :=
  (G.exterior x).filter (fun b => decide (G.hits R b = 0))

theorem missedPos (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a : α} (ha : G.adj x a) : 0 < (G.missed x (G.block x a)).length := by
  obtain ⟨b,eb,h⟩ := G.misses flat conn odd ha
  exact List.length_pos_of_mem (a := b) (List.mem_filter.mpr ⟨G.memExt.mpr eb,by simp [h]⟩)



omit [DecidableEq α] in
theorem leastBlock (L : List (List α)) (nz : 0 < L.length) :
    ∃ R ∈ L, ∀ T ∈ L, R.length ≤ T.length := by
  cases h : (L.map List.length).min? with
  | none =>
    have := List.min?_eq_none_iff.mp h
    simp at this
    simp [this] at nz
  | some a =>
    have k := (List.min?_eq_some_iff Nat.le_refl
      (fun i j => by rw [Nat.min_def];split <;> simp)
      (fun _ _ _ => Nat.le_min)).mp h
    obtain ⟨R,m,rfl⟩ := List.mem_map.mp k.1
    exact ⟨R,m,fun T mt => k.2 _ (List.mem_map.mpr ⟨T,mt,rfl⟩)⟩



structure Estimates (r t q a d m : Nat) where
  cut : d ≤ 2*r → q ≥ 3
  three : 0 < q → a = 3 → m + 3*r ≤ d + 9
  five : 0 < q → a = 5 → m + 3*r ≤ d + 13
  missing : q ≥ 2 → Missing (q + (r-t)) m
  four : q + (r-t) = 4 → q = 2 → Four a (t-a) d
  six : ∀ h : q ≥ 2, r = 16 → q + (r-t) = 6 → q = 2 → a = 5 → t-a = 7 →
    Six m (missing h).s


theorem reductionBlocks (flat : G.Flat) (conn : G.Connected)
    (odd : G.V.length % 2 = 1) (base : α)
    (degree : 16 ≤ G.deg base)
    (data : ∀ x L, G.Cover x (fun y => decide (0 < G.codeg x y)) L →
       ∀ R ∈ L, (∀ T ∈ L, R.length ≤ T.length) → G.V.length ≤ 61 →
       Nonempty (Estimates (G.deg x) L.flatten.length L.length R.length
          (G.exterior x).length (G.missed x R).length)) : 63 ≤ G.V.length := by
  by_cases small : G.V.length ≤ 61
  · let k := G.binaryRank
    have rank : k ≤ 29 := G.adjacencyRank flat conn odd small
    obtain ⟨x,L,cover,even,sizes,_⟩ := G.blockSelection flat odd

    have mul := G.degreeFour flat conn odd x
    have reg := G.regular flat conn base x
    have tl : L.flatten.length ≤ G.deg x := by
      rw [cover.2.2]
      exact List.length_filter_le _ _
    have nz : 0 < L.length := by
      by_cases e : L.length = 0
      · have z : L.flatten.length = 0 := by
          have nil := List.length_eq_zero_iff.mp e
          simp [nil]
        have := G.rankLower flat cover
        omega
      · omega
    obtain ⟨R,hR,least⟩ := leastBlock L nz
    obtain ⟨w⟩ := data x L cover R hR least small
    have est := sizeEstimates L R.length (fun b hb => ⟨(sizes b hb).1,least b hb⟩)
    have ha := sizes R hR
    have loc : Local G.V.length (G.deg x) G.binaryRank L.flatten.length := {
      p := L.length + (G.deg x - L.flatten.length)
      q := L.length
      a := R.length
      d := (G.exterior x).length
      m := (G.missed x R).length
      blocks := ⟨G.fourBlocks flat conn odd (by omega) cover,by omega,by omega⟩
      lowerRank := G.rankLower flat cover
      distance := G.distanceBound x
      parity := est.1
      sizes := by omega
      minimumSize := by intro _; omega
      minSum := by
        intro h
        have b := Nat.mul_le_mul_left R.length h
        rw [Nat.mul_comm R.length 2] at b
        exact Nat.le_trans b est.2
      fourSum := by
        intro h
        have b := Nat.mul_le_mul_left R.length h
        rw [Nat.mul_comm R.length 4] at b
        exact Nat.le_trans b est.2
      noLarge := by omega
      cut := w.cut
      three := w.three nz
      five := w.five nz
      missing := w.missing
      four := w.four
      six := w.six
    }
    exact False.elim (localExclusion loc (by omega) mul small rank (by omega))
  · omega


#print axioms reductionBlocks
end PC90318.Graph



