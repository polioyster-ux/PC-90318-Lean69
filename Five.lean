import Small

namespace PC90318.Graph
open Walsh
variable {α : Type} (G : Graph α) [DecidableEq α]

theorem overlap (flat : G.Flat) {x b c : α} (bx : b ≠ x) (cx : c ≠ x) (bc : b ≠ c) :
    let t := total (G.nbrs x) (fun z => (G.adj b z && G.adj c z).toNat)
    t = 0 ∨ t % 2 = 1 := by
  intro t
  by_cases e : t = 0
  · exact .inl e
  obtain ⟨z,mz,h⟩ := (positiveBit _ (fun z => G.adj b z && G.adj c z)).mp
    (show 0 < t by omega)
  simp only [Bool.and_eq_true] at h
  have p := G.oddTriple flat z b c x (by rw [G.sym];exact h.1)
    (by rw [G.sym];exact h.2) (by rw [G.sym];exact G.memNbr.mp mz) bc bx.symm cx.symm
  right
  unfold t
  rw [G.sumNbr x (fun z => G.adj b z && G.adj c z)]
  simpa only [triple,Bool.and_assoc] using p

omit [DecidableEq α] in
theorem pigeon (L : List α) (f g : α → Bool) :
    total L (fun i => (f i).toNat) + total L (fun i => (g i).toNat) ≤
    L.length + total L (fun i => (f i && g i).toNat) := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons i L ih =>
    unfold total at *
    cases h : f i <;> cases k : g i <;> simp [h,k] <;> omega

omit [DecidableEq α] in
theorem hitRow (R : List α) (b : α) :
    G.hits R b = total R (fun z => (G.adj b z).toNat) := by
  apply totalEq;intro i _;rw [G.sym]

omit [DecidableEq α] in
theorem inclCount (R : List α) (f g : α → Bool) :
    total R (fun i => (f i && g i).toNat) ≤ total R (fun i => (g i).toNat) := by
  apply sumLe;intro i _
  cases f i <;> simp

theorem innerOverlap (flat : G.Flat) {x a b c : α} (ha : G.adj x a)
    (hb : G.adj x b) (cx : c ≠ x) (bc : b ≠ c) :
    let t := total (G.block x a) (fun z => (G.adj b z && G.adj c z).toNat)
    t = 0 ∨ t % 2 = 1 := by
  intro t
  by_cases e : t = 0
  · exact .inl e
  obtain ⟨z,mz,h⟩ := (positiveBit _ (fun z => G.adj b z && G.adj c z)).mp
    (show 0 < t by omega)
  simp only [Bool.and_eq_true] at h
  have bx : b ≠ x := by intro eq;subst b;simp [G.loopless] at hb
  unfold t
  rw [G.innerRestrict flat ha mz hb (by rw [G.sym]; exact h.1) (G.adj c)]
  exact G.overlap flat bx cx bc



omit [DecidableEq α] in
theorem inclEq (R : List α) (f g : α → Bool)
    (h : total R (fun i => (f i && g i).toNat) = total R (fun i => (g i).toNat)) :
    ∀ i ∈ R, g i → f i := by
  induction R with
  | nil => simp
  | cons i R ih =>
    have le := inclCount R f g
    have e : total R (fun i => (f i && g i).toNat) = total R (fun i => (g i).toNat) ∧
        (g i → f i) := by
      unfold total at *
      cases a : f i <;> cases b : g i <;> simp [a,b] at h ⊢ <;> omega
    intro j m
    rcases List.mem_cons.mp m with rfl|mj
    · exact e.2
    exact ih e.1 j mj

theorem containsThree (flat : G.Flat) {x a b c : α} (ha : G.adj x a)
    (hb : G.adj x b) (ec : G.ext x c)
    (size : (G.block x a).length = 5)
    (big : G.hits (G.block x a) b = 4) (three : G.hits (G.block x a) c = 3) :
    ∀ i ∈ G.block x a, G.adj c i → G.adj b i := by
  have bc : b ≠ c := by intro h;subst c;rw [ec.2.1] at hb;contradiction
  have h := G.innerOverlap flat ha hb ec.1 bc
  dsimp only at h
  have p := pigeon (G.block x a) (G.adj b) (G.adj c)
  have le := inclCount (G.block x a) (G.adj b) (G.adj c)
  rw [G.hitRow] at big three
  apply inclEq
  omega

def triCols (x : α) (R : List α) :=
  (G.exterior x).filter (fun b => decide (G.hits R b = 3))

theorem commonThree {x a b c : α} (size : (G.block x a).length = 5)
    (h : G.hits (G.block x a) b = 3) (k : G.hits (G.block x a) c = 3) :
    0 < total (G.nbrs x) (fun z => (G.adj b z && G.adj c z).toNat) := by
  rw [G.hitRow] at h k
  have p := pigeon (G.block x a) (G.adj b) (G.adj c)
  have le := inclCount (G.nbrs x) (G.link x a) (fun z => G.adj b z && G.adj c z)
  unfold block at p h k size
  rw [crossFilter _ _ (fun z => G.adj b z && G.adj c z)] at p
  omega


theorem tripleCap (flat : G.Flat) {x a z v : α} (size : (G.block x a).length = 5)
    (mz : z ∈ G.block x a) (mv : v ∈ G.block x a) (ne : v ≠ z)
    (miss : ∀ b ∈ G.triCols x (G.block x a), G.adj b z = false) :
    (G.triCols x (G.block x a)).length + 2 ≤ G.deg x := by
  let R := G.block x a
  let T := G.triCols x R
  let J := (G.nbrs x).filter (· != z)
  have nd : J.Nodup := (G.nbrUnique x).sublist List.filter_sublist
  have nz := (List.mem_filter.mp mz).1
  have nv : v ∈ J := List.mem_filter.mpr ⟨(List.mem_filter.mp mv).1,by simp [ne]⟩
  have len : G.deg x = 1 + (1 + (J.filter (· != v)).length) := by
    unfold deg
    rw [removeLength _ z (G.nbrUnique x) nz, ← removeLength J v nd nv]
  let U := fun b i => G.adj b i ^^ G.link x a i
  let D := fun b i => U b i ^^ U b v
  have facts : ∀ b ∈ T, G.ext x b ∧ G.hits R b = 3 := by
    intro b m; obtain ⟨e,h⟩ := List.mem_filter.mp m
    exact ⟨G.memExt.mp e, of_decide_eq_true h⟩
  have bound : T.length ≤ (J.filter (· != v)).length := by
    apply dualBound _ _ ((G.unique.sublist List.filter_sublist).sublist List.filter_sublist) D G.adj
    intro b mb c mc
    obtain ⟨eb,hb⟩ := facts b mb
    obtain ⟨ec,hc⟩ := facts c mc
    have zero : ip (G.nbrs x) (fun _ => U b v) (G.adj c) = 0 := by
      cases U b v with
      | false => simp [ip,constantSum]
      | true =>
        have e := flat.1 x c ec.1.symm
        unfold ip
        simp only [Bool.true_and]
        rw [G.sumNbr x (G.adj c)]
        exact e
    have one : ip (G.nbrs x) (G.link x a) (G.adj c) = 1 := by
      rw [G.hitRow] at hc
      unfold R block at hc
      rw [crossFilter _ _ (G.adj c)] at hc
      unfold ip;rw [hc]
    have eq : ip (G.nbrs x) (D b) (G.adj c) =
        ip (J.filter (· != v)) (D b) (G.adj c) := by
      unfold ip
      rw [splitPoint _ z (G.nbrUnique x) nz,splitPoint J v nd nv]
      simp [miss c mc,D]
    rw [← eq]
    unfold D U
    rw [ipAdd,ipAdd,one,zero]
    by_cases same : b = c
    · subst b
      have e := flat.1 x c ec.1.symm
      simp only [ip,Bool.and_self,decide_true,Bool.toNat_true]
      rw [G.sumNbr x (G.adj c)]
      unfold codeg at e
      omega
    · have h := G.overlap flat eb.1 ec.1 same
      have p := G.commonThree size hb hc
      dsimp only at h
      simp [ip,same];omega
  change T.length + 2 ≤ _
  omega

omit [DecidableEq α] in
theorem hitLe (R : List α) (b : α) : G.hits R b ≤ R.length := by
  rw [G.hitRow,← filterSum]
  exact List.length_filter_le _ _

omit [DecidableEq α] in
theorem twoIn {R : List α} (nd : R.Nodup) {b : α} (h : 2 ≤ G.hits R b) :
    ∃ v ∈ R, ∃ w ∈ R, v ≠ w ∧ G.adj b v ∧ G.adj b w := by
  rw [G.hitRow,← filterSum] at h
  have n : (R.filter (G.adj b)).Nodup := nd.sublist List.filter_sublist
  have t : ∃ v w, v ∈ R.filter (G.adj b) ∧ w ∈ R.filter (G.adj b) ∧ v ≠ w := by
    generalize R.filter (G.adj b) = L at *
    match L with
    | [] | [_] => simp at h
    | v :: w :: _ =>
      exact ⟨v,w,by simp,by simp,fun e => (List.nodup_cons.mp n).1 (by simp [e])⟩
  obtain ⟨v,w,hv,hw,ne⟩ := t
  exact ⟨v,(List.mem_filter.mp hv).1,w,(List.mem_filter.mp hw).1,ne,
    (List.mem_filter.mp hv).2,(List.mem_filter.mp hw).2⟩

theorem twoCols (flat : G.Flat) {x a v w : α} (ha : G.adj x a)
    (mv : v ∈ G.block x a) (mw : w ∈ G.block x a) (ne : v ≠ w) :
    (∃ j, G.adj x j ∧ G.adj j v ∧ G.adj j w) ∧
    (∃ i, G.adj x i ∧ G.adj i v ∧ G.adj i w = false) := by
  have xv := G.memNbr.mp (List.mem_filter.mp mv).1
  have xw := G.memNbr.mp (List.mem_filter.mp mw).1
  have e := G.linkClass flat ha xw xv mw
  rw [G.testIP x v w xw] at e
  simp [mv,ne.symm,ip] at e
  have odd : total (G.nbrs x) (fun j => (G.adj v j && G.adj w j).toNat) % 2 = 1 := by omega
  constructor
  · obtain ⟨j,mj,h⟩ := (positiveBit (G.nbrs x) (fun j => G.adj v j && G.adj w j)).mp (by omega)
    simp only [Bool.and_eq_true] at h
    exact ⟨j,G.memNbr.mp mj,by rw [G.sym];exact h.1,by rw [G.sym];exact h.2⟩
  · apply Classical.byContradiction;intro no
    have eq : total (G.nbrs x) (fun j => (G.adj v j && G.adj w j).toNat) =
        total (G.nbrs x) (fun j => (G.adj v j).toNat) := by
      apply totalEq;intro i mi
      cases h : G.adj v i with
      | false => simp
      | true =>
        cases k : G.adj w i with
        | true => simp
        | false =>
          rw [G.sym] at h k
          exact False.elim (no ⟨i,G.memNbr.mp mi,h,k⟩)
    have nv : x ≠ v := by intro h;subst v;simp [G.loopless] at xv
    rw [eq,G.sumNbr x (G.adj v)] at odd
    have := flat.1 x v nv
    unfold codeg at this
    omega



theorem pairForcesFour (flat : G.Flat) {x a b j v w : α} (ha : G.adj x a)
    (size : (G.block x a).length = 5) (xj : G.adj x j) (bx : b ≠ x) (jb : j ≠ b)
    (mv : v ∈ G.block x a) (mw : w ∈ G.block x a) (ne : v ≠ w)
    (jv : G.adj j v) (jw : G.adj j w) (bv : G.adj b v) (bw : G.adj b w) :
    G.hits (G.block x a) j = 4 := by
  let R := G.block x a
  let f := fun z => (G.adj j z && G.adj b z).toNat
  have nd : R.Nodup := (G.nbrUnique x).sublist List.filter_sublist
  have p : 2 ≤ total R f := by
    have m : w ∈ R.filter (· != v) := List.mem_filter.mpr ⟨mw,by simp [ne.symm]⟩
    rw [splitPoint R v nd mv,splitPoint _ w (nd.sublist List.filter_sublist) m]
    simp [f,jv,jw,bv,bw];omega
  have odd : total R f = 0 ∨ total R f % 2 = 1 := G.innerOverlap flat ha xj bx jb
  have le : total R f ≤ G.hits R j := by
    rw [G.hitRow];apply sumLe;intro z _
    unfold f
    cases G.adj j z <;> cases G.adj b z <;> simp
  have ev : G.hits R j % 2 = 0 := G.blockZero flat ha j (G.memNbr.mpr xj)
  have lim := G.hitLe R j
  change R.length = 5 at size
  change G.hits R j = 4
  omega

theorem soleMiss {R : List α} (nd : R.Nodup) {j : α}
    (size : R.length = 5) (big : G.hits R j = 4) :
    ∃ z ∈ R, G.adj j z = false ∧ ∀ y ∈ R, y ≠ z → G.adj j y := by
  rw [G.hitRow,← filterSum] at big
  have ex : ∃ z ∈ R, G.adj j z = false := by
    apply Classical.byContradiction;intro no
    have e : R.filter (G.adj j) = R := List.filter_eq_self.mpr (by
      intro i m; cases h : G.adj j i with
      | true => rfl
      | false => exact False.elim (no ⟨i,m,h⟩))
    rw [e] at big;omega
  obtain ⟨z,mz,hz⟩ := ex
  refine ⟨z,mz,hz,?_⟩
  have l := removeLength R z nd mz
  rw [filterSum,splitPoint _ z nd mz,hz,← filterSum] at big
  simp only [Bool.toNat_false,Nat.zero_add] at big
  have e : (R.filter (· != z)).filter (G.adj j) = R.filter (· != z) :=
    List.Sublist.eq_of_length List.filter_sublist (by omega)
  intro y my ne
  exact List.filter_eq_self.mp e y (List.mem_filter.mpr ⟨my,by simp [ne]⟩)



theorem touchesCenter (flat : G.Flat) {x a j z i : α} (ha : G.adj x a)
    (xj : G.adj x j) (_mz : z ∈ G.block x a)
    (all : ∀ y ∈ G.block x a, y ≠ z → G.adj j y)
    (xi : G.adj x i) (ji : j ≠ i) (pos : 0 < G.hits (G.block x a) i) : G.adj i z := by
  have ix : i ≠ x := by intro e;subst i;simp [G.loopless] at xi
  have odd := G.innerOverlap flat ha xj ix ji
  dsimp only at odd
  have even : G.hits (G.block x a) i % 2 = 0 := G.blockZero flat ha i (G.memNbr.mpr xi)
  cases iz : G.adj i z with
  | true => rfl
  | false =>
    have e : total (G.block x a) (fun y => (G.adj j y && G.adj i y).toNat) =
        G.hits (G.block x a) i := by
      rw [G.hitRow]; apply totalEq;intro y my
      by_cases h : y = z
      · subst y;simp [iz]
      simp [all y my h]
    rw [e] at odd
    omega

theorem star (flat : G.Flat) {x a b : α} (ha : G.adj x a)
    (size : (G.block x a).length = 5) (eb : G.ext x b) (three : G.hits (G.block x a) b = 3) :
    ∃ j z, G.adj x j ∧ z ∈ G.block x a ∧ G.adj j z = false ∧
      (∀ c ∈ G.triCols x (G.block x a), G.adj c z = false) ∧
      ∀ i ∈ G.nbrs x, G.hits (G.block x a) i ≤
        4 * (decide (i = j)).toNat + 2 * (G.adj z i).toNat := by
  let R := G.block x a
  have nd : R.Nodup := (G.nbrUnique x).sublist List.filter_sublist
  obtain ⟨v,mv,w,mw,ne,bv,bw⟩ := G.twoIn nd (b := b) (by unfold R;omega)
  obtain ⟨⟨j,xj,jv,jw⟩,⟨k,xk,kv,kw⟩⟩ := G.twoCols flat ha mv mw ne
  have diff (i) (xi : G.adj x i) : i ≠ b := by intro e; subst i;rw [eb.2.1] at xi;contradiction
  have big := G.pairForcesFour flat ha size xj eb.1 (diff j xj) mv mw ne jv jw bv bw
  obtain ⟨z,mz,jz,all⟩ := G.soleMiss nd size big
  refine ⟨j,z,xj,mz,jz,?_,?_⟩
  · intro c mc
    obtain ⟨e,h⟩ := List.mem_filter.mp mc
    have t := G.containsThree flat ha xj (G.memExt.mp e) size big (of_decide_eq_true h)
    cases cz : G.adj c z with
    | false => rfl
    | true => exact (t z mz cz).symm.trans jz
  · have jk : j ≠ k := by intro e;subst k;rw [jw] at kw;contradiction
    have kp : 0 < G.hits R k := G.hitsPos.mpr ⟨v,mv,by rw [G.sym];exact kv⟩
    have kz := G.touchesCenter flat ha xj mz all xk jk kp
    have notBig : G.hits R k ≠ 4 := by
      intro h
      have := G.containsThree flat ha xk eb size h three w mw bw
      rw [kw] at this;contradiction
    intro i mi
    have xi := G.memNbr.mp mi
    by_cases eq : i = j
    · subst i;simp [big]
    by_cases pos : 0 < G.hits R i
    · have iz := G.touchesCenter flat ha xj mz all xi (Ne.symm eq) pos
      have small : G.hits R i ≠ 4 := by
        intro h
        have iv := G.containsThree flat ha xi eb size h three v mv bv
        have ki : k ≠ i := by intro e;subst i;contradiction
        have ix : i ≠ x := by intro e;subst i;simp [G.loopless] at xi
        have vz : v ≠ z := by intro e;subst z;rw [jv] at jz;contradiction
        exact notBig (G.pairForcesFour flat ha size xk ix ki mv mz vz kv kz iv iz)
      have ev : G.hits R i % 2 = 0 := G.blockZero flat ha i mi
      have lim := G.hitLe R i
      rw [G.sym z i,iz]
      change R.length = 5 at size
      change G.hits R i ≤ _
      simp [eq];omega
    · exact Nat.le_trans (Nat.le_of_not_gt pos) (Nat.zero_le _)



omit [DecidableEq α] in
theorem timesSum (L : List α) (n : Nat) (f : α → Nat) :
    total L (fun i => n * f i) = n * total L f := by
  induction L with
  | nil => simp [total]
  | cons i L ih => unfold total at *;simp [ih,Nat.mul_add]

theorem starBounds (flat : G.Flat) {x a b : α} (ha : G.adj x a)
    (size : (G.block x a).length = 5) (eb : G.ext x b) (three : G.hits (G.block x a) b = 3) :
    total (G.nbrs x) (G.hits (G.block x a)) ≤ 12 ∧
    (G.triCols x (G.block x a)).length + 2 ≤ G.deg x := by
  obtain ⟨j,z,xj,mz,jz,miss,bound⟩ := G.star flat ha size eb three
  constructor
  · have t := sumLe _ _ _ bound
    rw [total_add,timesSum,timesSum,countOne _ (G.nbrUnique x) j,G.sumNbr x (G.adj z)] at t
    have le := G.innerBound flat ha mz
    unfold codeg at le
    simp [G.memNbr.mpr xj] at t
    omega
  · obtain ⟨v,mv,w,mw,ne,_,_⟩ := G.twoIn
      (R := G.block x a) ((G.nbrUnique x).sublist List.filter_sublist) (b := b) (by omega)
    by_cases h : v = z
    · subst v;exact G.tripleCap flat size mz mw ne.symm miss
    exact G.tripleCap flat size mz mv h miss

theorem incidence (flat : G.Flat) (conn : G.Connected) {x : α} {R : List α}
    (inside : ∀ i ∈ R, G.adj x i) :
    R.length * G.deg x = R.length + total (G.nbrs x) (G.hits R) +
      total (G.exterior x) (G.hits R) := by
  have e : total R (fun _ => G.deg x) = total R (fun y =>
      1 + total (G.nbrs x) (fun i => (G.adj y i).toNat) +
      total (G.exterior x) (fun b => (G.adj y b).toNat)) := by
    apply totalEq;intro i mi
    rw [G.regular flat conn x i,G.outerCount (inside i mi),G.sumNbr x (G.adj i)];rfl
  rw [total_add,total_add,constantSum,constantSum,Nat.mul_one,
    swapTotal R (G.nbrs x) (fun y i => (G.adj y i).toNat),
    swapTotal R (G.exterior x) (fun y i => (G.adj y i).toNat)] at e
  exact e

theorem fiveBound (flat : G.Flat) (conn : G.Connected) {x a : α} (ha : G.adj x a)
    (high : 6 ≤ G.deg x) (act : 0 < G.codeg x a) (size : (G.block x a).length = 5) :
    (G.missed x (G.block x a)).length + 3 * G.deg x ≤ (G.exterior x).length + 13 := by
  let R := G.block x a
  have bound : (G.missed x R).length + total (G.exterior x) (G.hits R) ≤
      (G.exterior x).length + 2 * (G.triCols x R).length := by
    unfold missed triCols
    rw [filterSum,filterSum,← total_add,← timesSum]
    have h : (G.exterior x).length = total (G.exterior x) (fun _ => 1) := by simp [constantSum]
    rw [h,← total_add]
    apply sumLe;intro b mb
    by_cases z : G.hits R b = 0
    · simp [z]
    · have p : G.hits R b < R.length := G.partialHit flat ha act (G.memExt.mp mb)
      have t : G.hits R b % 2 = 1 := G.oddHit flat ha (G.memExt.mp mb) (by change 0 < G.hits R b;omega)
      change R.length = 5 at size
      by_cases k : G.hits R b = 3
      · simp [k]
      simp [z,k];omega
  by_cases ex : ∃ b ∈ G.exterior x, G.hits R b = 3
  · obtain ⟨b,mb,h⟩ := ex
    have e := G.incidence flat conn (R := G.block x a)
      (fun i mi => G.memNbr.mp (List.mem_filter.mp mi).1)
    rw [size] at e
    have := G.starBounds flat ha size (G.memExt.mp mb) h
    unfold R at bound
    omega
  · have zero : G.triCols x R = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro b m;obtain ⟨mb,h⟩ := List.mem_filter.mp m
      exact ex ⟨b,mb,of_decide_eq_true h⟩
    rw [zero,List.length_nil] at bound
    have t := G.touchBound flat conn ha
    dsimp only at t
    rw [size] at t
    unfold R at bound
    omega

#print axioms fiveBound

theorem highProfile (flat : G.Flat) (conn : G.Connected)
    (odd : G.V.length % 2 = 1) (small : G.V.length ≤ 61) (base : α)
    (degree : 20 ≤ G.deg base) :
    ∃ x L, G.Cover x (fun y => decide (0 < G.codeg x y)) L ∧ L.length = 2 ∧
      (G.deg x = 20 ∨ G.deg x = 24) ∧ (G.exterior x).length ≤ 2 * G.deg x ∧
      ∀ R ∈ L, 7 ≤ R.length := by
  obtain ⟨x,L,cover,even,sizes,_⟩ := G.blockSelection flat odd
  have reg := G.regular flat conn base x
  have mul := G.degreeFour flat conn odd x
  have cap := G.degreeCap flat conn odd small x
  have dist := G.distanceBound x
  have tl : L.flatten.length ≤ G.deg x := by
    rw [cover.2.2];exact List.length_filter_le _ _
  have lower : ∀ R ∈ L, 7 ≤ R.length := by
    intro R m
    have := sizes R m
    obtain ⟨a,ma,act,rfl⟩ := cover.1 R m
    have ha := G.memNbr.mp ma
    have := G.noThree flat conn odd small (by omega) ha act
    have := G.fiveBound flat conn ha (by omega) act
    omega
  have est := sizeEstimates L 7 (fun R h => ⟨(sizes R h).1,lower R h⟩)
  have nz : 0 < L.length := by
    by_cases h : L = []
    · have := G.degreePlusBlocks flat conn odd small cover
      simp [h] at this;omega
    exact Nat.pos_of_ne_zero (fun e => h (List.length_eq_zero_iff.mp e))
  exact ⟨x,L,cover,by omega,by omega,by omega,lower⟩

def CutHigh : Prop :=
  ∀ x L, G.Cover x (fun y => decide (0 < G.codeg x y)) L →
    (G.deg x = 20 ∨ G.deg x = 24) → (G.exterior x).length ≤ 2 * G.deg x →
    (∀ R ∈ L, 7 ≤ R.length) → L.length ≠ 2

structure AtSixteen (t q a d m : Nat) where
  missing : Missing (q + (16-t)) m
  four : q + (16-t) = 4 → q = 2 → Four a (t-a) d
  six : q + (16-t) = 6 → q = 2 → a = 5 → t-a = 7 → Six m missing.s

#print axioms highProfile


theorem reductionFive (flat : G.Flat) (conn : G.Connected)
    (odd : G.V.length % 2 = 1) (base : α)
    (degree : 16 ≤ G.deg base) (cut : G.CutHigh)
    (data : ∀ x L, G.Cover x (fun y => decide (0 < G.codeg x y)) L →
       G.deg x = 16 → G.V.length ≤ 61 → L.length % 2 = 0 → 2 ≤ L.length →
       ∀ R ∈ L, (∀ T ∈ L, R.length ≤ T.length) →
       Nonempty (AtSixteen L.flatten.length L.length R.length
          (G.exterior x).length (G.missed x R).length)) : 63 ≤ G.V.length := by
  by_cases small : G.V.length ≤ 61
  · exfalso
    by_cases high : 20 ≤ G.deg base
    · obtain ⟨x,L,c,q,r,d,lo⟩ := G.highProfile flat conn odd small base high
      exact cut x L c r d lo q
    obtain ⟨x,L,cover,even,sizes,_⟩ := G.blockSelection flat odd
    have reg := G.regular flat conn base x
    have mul := G.degreeFour flat conn odd x
    have r : G.deg x = 16 := by omega
    have dist := G.distanceBound x
    have tl : L.flatten.length ≤ G.deg x := by
      rw [cover.2.2];exact List.length_filter_le _ _
    have p4 := G.fourBlocks flat conn odd (by omega) cover
    have q : 2 ≤ L.length := by
      by_cases h : L = []
      · have := G.degreePlusBlocks flat conn odd small cover
        simp [h] at this;omega
      have nz := mt List.length_eq_zero_iff.mp h
      omega
    obtain ⟨R,hR,least⟩ := leastBlock L (by omega)
    obtain ⟨w⟩ := data x L cover r small even q R hR least
    have ha := sizes R hR
    have est := sizeEstimates L R.length (fun b hb => ⟨(sizes b hb).1,least b hb⟩)
    have two := Nat.mul_le_mul_left R.length q
    have mb := missingBound w.missing
    obtain ⟨a,ma,act,rfl⟩ := cover.1 R hR
    have th := G.threeBound flat conn (G.memNbr.mp ma) act
    have fi := G.fiveBound flat conn (G.memNbr.mp ma) (by omega) act
    have a5 : 5 ≤ (G.block x a).length := by omega
    have q2 : L.length = 2 := by
      have h := Nat.mul_le_mul_right L.length a5
      omega
    by_cases hp : L.length + (16 - L.flatten.length) = 4
    · have := fourBound (w.four hp q2)
      omega
    · have hp6 : L.length + (16 - L.flatten.length) = 6 := by omega
      obtain ⟨missing,_,six⟩ := w
      have s := six hp6 q2 (by omega) (by omega)
      have finish {p m : Nat} (e : p = 6) (u : Missing p m) (v : Six m u.s)
          (h : m ≤ 9) : False := by
        subst p
        exact sixExcluded u h v
      exact finish hp6 missing s (by omega)
  · omega

#print axioms reductionFive
end PC90318.Graph

