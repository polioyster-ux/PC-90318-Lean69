import Cut

namespace PC90318.Graph
open Walsh
variable {α β : Type} (G : Graph α) [DecidableEq α]

-- The pairing matrix has diagonal one and zeros above the diagonal.
def Tri (L : List α) (U V : β → Vec α) : List β → Prop
  | [] => True
  | i :: B => ip L (U i) (V i) = 1 ∧ (∀ j ∈ B, ip L (U i) (V j) = 0) ∧ Tri L U V B

omit [DecidableEq α] in
theorem triCongr {L M : List α} {U V X Y : β → Vec α} {B : List β}
    (h : Tri L U V B) (e : ∀ i ∈ B, ∀ j ∈ B, ip M (X i) (Y j) = ip L (U i) (V j)) :
    Tri M X Y B := by
  induction B with
  | nil => trivial
  | cons i B ih =>
    obtain ⟨d,o,t⟩ := h
    have m : i ∈ i :: B := by simp
    have s : ∀ j ∈ B, j ∈ i :: B := fun _ n => List.mem_cons_of_mem _ n
    exact ⟨(e i m i m).trans d,fun j n => (e i m j (s j n)).trans (o j n),
      ih t (fun j n k p => e j (s j n) k (s k p))⟩

theorem triBound {B : List β} {L : List α} (nd : L.Nodup) {U V : β → Vec α}
    (h : Tri L U V B) : B.length ≤ L.length := by
  induction B generalizing L U with
  | nil => simp
  | cons i B ih =>
    obtain ⟨d,o,t⟩ := h
    unfold ip at d
    obtain ⟨a,ma,p⟩ := (positiveBit L (fun j => U i j && V i j)).mp (by omega)
    simp only [Bool.and_eq_true] at p
    let X := fun j b => U j b ^^ (U j a && U i b)
    have h' : Tri (L.filter (· != a)) X V B := by
      apply triCongr t
      intro j _ k mk
      have z : X j a = false := by simp [X,p.1]
      have eq : ip L (X j) (V k) = ip (L.filter (· != a)) (X j) (V k) := by
        unfold ip
        rw [splitPoint L a nd ma,z];simp
      rw [← eq]
      unfold X
      cases U j a with
      | false => simp
      | true =>
        simp only [Bool.true_and]
        rw [ipAdd,o k mk]
        unfold ip;omega
    have le := ih (nd.sublist List.filter_sublist) h'
    rw [removeLength L a nd ma,List.length_cons]
    omega

omit [DecidableEq α] in
theorem triJoin {B C : List β} {L : List α} {U V : β → Vec α}
    (b : Tri L U V B) (c : Tri L U V C)
    (o : ∀ i ∈ B, ∀ j ∈ C, ip L (U i) (V j) = 0) : Tri L U V (B ++ C) := by
  induction B with
  | nil => exact c
  | cons i B ih =>
    obtain ⟨d,e,t⟩ := b
    refine ⟨d,?_,ih t (fun j m => o j (List.mem_cons_of_mem _ m))⟩
    intro j m
    exact (List.mem_append.mp m).elim (e j) (o i (by simp) j)

def delta (a : α) : Vec α := fun i => decide (i = a)

theorem atDelta {L : List α} (nd : L.Nodup) {i : α} (m : i ∈ L) (v : Vec α) :
    ip L (delta i) v = (v i).toNat := by
  unfold ip
  rw [splitPoint L i nd m]
  rw [totalEq (L := L.filter (· != i)) (g := fun _ => 0) (by
    intro j mj
    have nj : j ≠ i := by simpa using (List.mem_filter.mp mj).2
    simp [delta,nj])]
  cases e : v i <;> simp [delta,e,constantSum]


abbrev Flag (L : List α) := @Tri α (Vec α × Vec α) L Prod.fst Prod.snd

omit [DecidableEq α] in
theorem flagDual {L : List α} [DecidableEq β] {B : List β} (nd : B.Nodup)
    (U V : β → Vec α)
    (pair : ∀ i ∈ B, ∀ j ∈ B, ip L (U i) (V j) = (decide (i = j)).toNat) :
    Flag L (B.map (fun i => (U i,V i))) := by
  induction B with
  | nil => trivial
  | cons i B ih =>
    obtain ⟨nm,nu⟩ := List.nodup_cons.mp nd
    have m : i ∈ i :: B := by simp
    have s : ∀ j ∈ B, j ∈ i :: B := fun _ n => List.mem_cons_of_mem _ n
    refine ⟨by simpa using pair i m i m,?_,ih nu (fun j n k p => pair j (s j n) k (s k p))⟩
    intro w mw
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mw
    have ne : i ≠ j := by intro e;subst j;contradiction
    simpa [ne] using pair i m j (s j mj)

theorem extendFour {L : List α} (nd : L.Nodup) {B : List (Vec α × Vec α)}
    (flag : Flag L B) {d e : Vec α} {i j : α} (mi : i ∈ L) (mj : j ∈ L)
    (di : d i) (ei : e i = false) (ej : e j)
    (ann : ∀ v, v = d ∨ v = e →
      (ip L v d = 0 ∧ ip L v e = 0) ∧
      ∀ p ∈ B, ip L v p.1 = 0 ∧ ip L v p.2 = 0) :
    B.length + 4 ≤ L.length := by
  let P := [(e,delta j),(d,delta i)]
  let Q := [(delta i,d),(delta j,e)]
  have p : Flag L P := by
    simp [Flag,P,Tri,symIP L e (delta j),symIP L e (delta i),symIP L d (delta i),
      atDelta nd mi,atDelta nd mj,di,ei,ej]
  have q : Flag L Q := by simp [Flag,Q,Tri,atDelta nd mi,atDelta nd mj,di,ei,ej]
  have h : Flag L (B ++ Q) := by
    apply triJoin flag q
    intro w mw z mz
    simp only [Q,List.mem_cons,List.not_mem_nil,or_false] at mz
    rcases mz with rfl|rfl
    · exact (symIP _ _ _).trans ((ann d (.inl rfl)).2 w mw).1
    · exact (symIP _ _ _).trans ((ann e (.inr rfl)).2 w mw).1
  have t : Flag L (P ++ (B ++ Q)) := by
    apply triJoin p h
    intro w mw z mz
    have a : w.1 = d ∨ w.1 = e := by
      simp only [P,List.mem_cons,List.not_mem_nil,or_false] at mw
      rcases mw with rfl|rfl <;> simp
    rcases List.mem_append.mp mz with m|m
    · exact ((ann w.1 a).2 z m).2
    simp only [Q,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact (ann w.1 a).1.1
    · exact (ann w.1 a).1.2
  have le := triBound nd t
  simp [P,Q] at le;omega

theorem splitRows {x y : α} (hy : G.adj x y) (f : Vec α) :
    total G.V (fun b => (G.adj y b && f b).toNat) =
    (f x).toNat + total (G.nbrs x) (fun b => (G.adj y b && f b).toNat) +
      total (G.exterior x) (fun b => (G.adj y b && f b).toNat) := by

  have e : (f x).toNat = total G.V (fun b => if b = x then (f x).toNat else 0) := by
    rw [splitPoint G.V x G.unique (G.complete x)]
    rw [totalEq (L := G.V.filter (· != x)) (g := fun _ => 0) (by
      intro b mb;have ne : b ≠ x := by simpa using (List.mem_filter.mp mb).2
      simp [ne]),constantSum];simp
  rw [e,nbrs,exterior,sumFiltered,sumFiltered,← total_add,← total_add]
  apply totalEq;intro b _
  by_cases eq : b = x
  · subst b;rw [G.sym y x];simp [hy,G.loopless]
  cases h : G.adj y b with
  | false => simp [eq]
  | true =>
    have p : 0 < G.codeg x b := (positiveBit G.V
      (fun z => G.adj x z && G.adj b z)).mpr
      ⟨y,G.complete y,by rw [G.sym b y];simp [hy,h]⟩
    cases G.adj x b <;> simp [eq,p]

theorem missBit (flat : G.Flat) {x a b : α} (ha : G.adj x a) (eb : G.ext x b) :
    (G.hits (G.block x a) b = 0) ↔ mix G.adj (G.block x a) b = false := by
  have h : (mix G.adj (G.block x a) b).toNat = G.hits (G.block x a) b % 2 :=
    mixEval _ _ _
  constructor
  · intro z;rw [z] at h;simpa using h
  · intro z;rw [z] at h
    have := G.oddHit flat ha eb
    simp at h;omega

theorem splitMiss (flat : G.Flat) {x a : α} (ha : G.adj x a) (f : α → Nat) :
    total (G.exterior x) f = total (G.selected x (G.block x a)) f +
      total (G.missed x (G.block x a)) f := by
  rw [selected,missed,sumFiltered,sumFiltered,← total_add]
  apply totalEq;intro b mb
  simp only [decide_eq_true_eq,G.missBit flat ha (G.memExt.mp mb)]
  cases mix G.adj (G.block x a) b <;> simp

theorem missedGram (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a y z : α} (ha : G.adj x a) (hy : G.adj x y) (hz : G.adj x z)
    (ny : y ∉ G.block x a) (nz : z ∉ G.block x a) :
    ip (G.missed x (G.block x a)) (G.adj y) (G.adj z) =
      (decide (z ∉ G.block x y)).toNat := by
  have e := G.rowsOrth flat conn odd y z
  unfold ip at e
  rw [G.splitRows hy (G.adj z),G.splitMiss flat ha,G.sym z x,hz] at e
  have s := G.cutGram flat conn odd (G.blockCut flat ha) hy hz
  have nd : (G.block x a).Nodup := (G.nbrUnique x).sublist List.filter_sublist
  unfold multiplicity at s
  rw [countOne _ nd y,countOne _ nd z] at s
  simp only [ny,nz,decide_false,Bool.toNat_false,Nat.add_zero,ip] at s
  have t := G.linkClass flat hy hy hz (G.selfLink flat x y hy)
  rw [G.testIP x z y hy,symIP] at t
  unfold ip at t ⊢
  simp only [Bool.toNat_true] at e
  by_cases h : z ∈ G.block x y <;> simp [h] at t ⊢ <;> omega

#print axioms missedGram


theorem rowClass (flat : G.Flat) {x b y z : α} (hb : G.adj x b)
    (my : y ∈ G.block x b) (hz : G.adj x z) :
    z ∈ G.block x y ↔ z ∈ G.block x b := by
  have hy := G.memNbr.mp (List.mem_filter.mp my).1
  have h := (G.linkClass flat hy hy hz (G.selfLink flat x y hy)).symm.trans
    (G.linkClass flat hb hy hz my)
  by_cases k : z ∈ G.block x y <;> by_cases l : z ∈ G.block x b <;>
    simp [k,l] at h ⊢

theorem twoPatterns (flat : G.Flat) {x b : α} (hb : G.adj x b) (act : 0 < G.codeg x b)
    {M : List α} (sub : M ⊆ G.exterior x)
    (all : ∀ y ∈ G.block x b, ∃ i ∈ M, G.adj y i) :
    ∃ i ∈ M, ∃ j ∈ M, ∃ y ∈ G.block x b, ∃ z ∈ G.block x b,
      ∃ v ∈ G.block x b, ∃ w ∈ G.block x b,
      G.adj y i ≠ G.adj z i ∧ G.adj v i = G.adj w i ∧ G.adj v j ≠ G.adj w j := by
  let B := G.block x b
  have mb := G.selfLink flat x b hb
  obtain ⟨i,mi,bi⟩ := all b mb
  have ex (c) (mc : c ∈ M) : ∃ z ∈ B, G.adj z c = false := by
    apply Classical.byContradiction;intro no
    have e : G.hits B c = B.length := by
      unfold hits
      rw [totalEq (g := fun _ => 1) (by
        intro y my
        cases h : G.adj y c with
        | true => rfl
        | false => exact False.elim (no ⟨y,my,h⟩)),constantSum,Nat.mul_one]
    have h : G.hits B c < B.length := G.partialHit flat hb act (G.memExt.mp (sub mc))
    omega
  obtain ⟨z,mz,zi⟩ := ex i mi
  obtain ⟨j,mj,zj⟩ := all z mz
  refine ⟨i,mi,j,mj,b,mb,z,mz,?_⟩
  apply Classical.byContradiction;intro no
  have same (v) (mv : v ∈ B) (w) (mw : w ∈ B) (e : G.adj v i = G.adj w i) :
      G.adj v j = G.adj w j := by
    apply Classical.byContradiction;intro h
    exact no ⟨v,mv,w,mw,by simp [bi,zi],e,h⟩
  obtain ⟨k,mk,kj⟩ := ex j mj
  have ki : G.adj k i = true := by
    cases t : G.adj k i with
    | true => rfl
    | false =>
      have := same k mk z mz (t.trans zi.symm)
      rw [kj,zj] at this;contradiction
  have e : G.hits B i + G.hits B j = B.length := by
    unfold hits
    rw [← total_add,totalEq (g := fun _ => 1) (by
      intro v mv
      cases h : G.adj v i with
      | false => rw [same v mv z mz (h.trans zi.symm),zj];rfl
      | true => rw [same v mv k mk (h.trans ki.symm),kj];rfl),constantSum,Nat.mul_one]
  have oi : G.hits B i % 2 = 1 := G.oddHit flat hb (G.memExt.mp (sub mi))
    (G.hitsPos.mpr ⟨b,mb,bi⟩)
  have oj : G.hits B j % 2 = 1 := G.oddHit flat hb (G.memExt.mp (sub mj))
    (G.hitsPos.mpr ⟨z,mz,zj⟩)
  have ob : B.length % 2 = 1 := G.blockOdd flat x b hb
  omega




theorem sameBlock (flat : G.Flat) {x b y : α} (hb : G.adj x b)
    (my : y ∈ G.block x b) : G.block x y = G.block x b := by
  apply List.filter_congr;intro z mz
  have e := G.rowClass flat hb my (G.memNbr.mp mz)
  simp only [block,List.mem_filter,mz,true_and] at e
  cases h : G.link x y z <;> cases k : G.link x b z <;> simp [h,k] at e ⊢

theorem blockList (flat : G.Flat) {x : α} {L : List (List α)}
    (cover : G.Cover x (fun y => decide (0 < G.codeg x y)) L) :
    ∃ B : List (List α), B.length = L.length + (G.deg x - L.flatten.length) ∧
      B.Nodup ∧ (∀ R ∈ B, ∃ a, G.adj x a ∧ R = G.block x a) ∧
      (∀ a, G.adj x a → G.block x a ∈ B) := by
  obtain ⟨B,h,ok,cov⟩ := G.fullCover flat cover
  have nd := (G.separateFacts (x := x) B (by
    intro R m;obtain ⟨a,ha,rfl⟩ := ok R m
    exact ⟨List.length_pos_of_mem (G.selfLink flat x a ha),
      (G.nbrUnique x).sublist List.filter_sublist,(G.blockCut flat ha).inside,
      G.blockZero flat ha⟩) (by intro i;rw [cov];cases G.adj x i <;> decide)).1
  refine ⟨B,h,nd,ok,?_⟩
  intro a ha
  have e := cov a
  rw [ha] at e
  obtain ⟨R,m,p⟩ := (positiveBit B (fun R => decide (a ∈ R))).mp (by rw [e];decide)
  obtain ⟨b,hb,rfl⟩ := ok R m
  rw [G.sameBlock flat hb (of_decide_eq_true p)]
  exact m

theorem representatives (flat : G.Flat) {x a b : α} (ha : G.adj x a) (hb : G.adj x b)
    (ab : G.block x a ≠ G.block x b) {L : List (List α)}
    (cover : G.Cover x (fun y => decide (0 < G.codeg x y)) L) :
    ∃ C : List (List α), C.Nodup ∧
      C.length + 2 = L.length + (G.deg x - L.flatten.length) ∧
      ∀ R ∈ C, R ≠ G.block x a ∧ R ≠ G.block x b ∧ G.adj x (R.headD x) ∧
      G.block x (R.headD x) = R := by
  obtain ⟨B,h,nd,ok,all⟩ := G.blockList flat cover
  let D := B.erase (G.block x a)
  have bd : G.block x b ∈ D := (List.mem_erase_of_ne ab.symm).mpr (all _ hb)
  have nu : D.Nodup := nd.erase _
  refine ⟨D.erase (G.block x b),nu.erase _,?_,?_⟩
  · have l : D.length = B.length - 1 := List.length_erase_of_mem (all _ ha)
    have := List.length_pos_of_mem bd
    rw [List.length_erase_of_mem bd];omega
  intro R m
  have rd : R ∈ D := List.erase_subset m
  refine ⟨fun e => nd.not_mem_erase (e ▸ rd),fun e => nu.not_mem_erase (e ▸ m),?_⟩
  obtain ⟨y,hy,rfl⟩ := ok R (List.erase_subset rd)
  have mem : (G.block x y).headD x ∈ G.block x y := by
    have := G.selfLink flat x y hy
    generalize G.block x y = W at this ⊢
    cases W <;> simp_all only [List.not_mem_nil,List.headD_cons,List.mem_cons,true_or]
  exact ⟨G.memNbr.mp (List.mem_filter.mp mem).1,G.sameBlock flat hy mem⟩



theorem outsideGram (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a y z : α} (ha : G.adj x a) (hy : G.adj x y) (hz : G.adj x z)
    (ny : G.block x y ≠ G.block x a) (nz : G.block x z ≠ G.block x a) :
    ip (G.missed x (G.block x a)) (G.adj y) (G.adj z) =
      (decide (G.block x z ≠ G.block x y)).toNat := by
  rw [G.missedGram flat conn odd ha hy hz
    (fun m => ny (G.sameBlock flat ha m)) (fun m => nz (G.sameBlock flat ha m))]
  have e : z ∈ G.block x y ↔ G.block x z = G.block x y :=
    ⟨G.sameBlock flat hy,fun h => h ▸ G.selfLink flat x z hz⟩
  simp [e]

theorem missingCount (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b : α} (ha : G.adj x a) (hb : G.adj x b) (act : 0 < G.codeg x b)
    (ab : G.block x a ≠ G.block x b) {L : List (List α)}
    (cover : G.Cover x (fun y => decide (0 < G.codeg x y)) L) :
    L.length + (G.deg x - L.flatten.length) + 2 ≤ (G.missed x (G.block x a)).length := by
  let M := G.missed x (G.block x a)
  obtain ⟨C,nd,len,ok⟩ := G.representatives flat ha hb ab cover
  have p := G.fourBlocks flat conn odd (List.length_pos_of_mem (G.memNbr.mpr ha)) cover
  obtain ⟨Q,mq⟩ := List.exists_mem_of_ne_nil C (List.length_pos_iff.mp (by omega))
  have outside (R) (mr : R ∈ C) : G.block x (R.headD x) ≠ G.block x a := by
    rw [(ok R mr).2.2.2];exact (ok R mr).1
  have cross (R) (mr : R ∈ C) (y) (my : y ∈ G.block x b) :
      ip M (G.adj y) (G.adj (R.headD x)) = 1 := by
    have eq := G.sameBlock flat hb my
    unfold M
    rw [G.outsideGram flat conn odd ha (G.memNbr.mp (List.mem_filter.mp my).1)
      (ok R mr).2.2.1 (by rw [eq];exact ab.symm) (outside R mr),eq,(ok R mr).2.2.2]
    simp [(ok R mr).2.1]
  have zero (y) (my : y ∈ G.block x b) (z) (mz : z ∈ G.block x b) :
      ip M (G.adj y) (G.adj z) = 0 := by
    have e := G.sameBlock flat hb my
    have f := G.sameBlock flat hb mz
    unfold M
    rw [G.outsideGram flat conn odd ha (G.memNbr.mp (List.mem_filter.mp my).1)
      (G.memNbr.mp (List.mem_filter.mp mz).1) (by rw [e];exact ab.symm)
      (by rw [f];exact ab.symm),e,f];simp
  have all (y) (my : y ∈ G.block x b) : ∃ i ∈ M, G.adj y i := by
    have h := cross Q mq y my
    unfold ip at h
    obtain ⟨i,mi,t⟩ := (positiveBit M (fun i => G.adj y i && G.adj (Q.headD x) i)).mp (by omega)
    exact ⟨i,mi,(Bool.and_eq_true _ _ |>.mp t).1⟩
  obtain ⟨i,mi,j,mj,y,my,z,mz,v,mv,w,mw,di,ei,ej⟩ :=
    G.twoPatterns flat hb act (M := M) List.filter_sublist.subset all
  let U := fun R : List α => G.adj (R.headD x)
  let V := fun R => plus (U R) (G.adj b)
  let F := C.map (fun R => (U R,V R))
  have flag : Flag M F := by
    apply flagDual nd U V
    intro R mr T mt
    have c := cross R mr b (G.selfLink flat x b hb)
    unfold V plus U
    rw [symIP,ipAdd,c]
    unfold M
    rw [G.outsideGram flat conn odd ha (ok T mt).2.2.1 (ok R mr).2.2.1
      (outside T mt) (outside R mr),(ok T mt).2.2.2,(ok R mr).2.2.2]
    by_cases h : R = T <;> simp [h]
  let d := plus (G.adj y) (G.adj z)
  let e := plus (G.adj v) (G.adj w)
  have size : F.length + 4 ≤ M.length := by
    have nu : M.Nodup := (G.unique.sublist List.filter_sublist).sublist List.filter_sublist
    apply extendFour nu flag (d := d) (e := e) mi mj
    · unfold d plus;cases h : G.adj y i <;> cases k : G.adj z i <;> simp [h,k] at di ⊢
    · simp [e,plus,ei]
    · unfold e plus;cases h : G.adj v j <;> cases k : G.adj w j <;> simp [h,k] at ej ⊢
    intro u hu
    have ann (l) (ml : l ∈ G.block x b) : ip M u (G.adj l) = 0 := by
      rcases hu with rfl|rfl
      · unfold d plus;rw [ipAdd,zero y my l ml,zero z mz l ml]
      · unfold e plus;rw [ipAdd,zero v mv l ml,zero w mw l ml]
    have right (l) (ml : l ∈ G.block x b) : ip M (G.adj l) u = 0 :=
      (symIP _ _ _).trans (ann l ml)
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [symIP];unfold d plus;rw [ipAdd,right y my,right z mz]
    · rw [symIP];unfold e plus;rw [ipAdd,right v mv,right w mw]
    intro pair m
    obtain ⟨R,mr,rfl⟩ := List.mem_map.mp m
    have t : ip M u (U R) = 0 := by
      unfold U
      rcases hu with rfl|rfl
      · unfold d plus;rw [ipAdd,cross R mr y my,cross R mr z mz]
      · unfold e plus;rw [ipAdd,cross R mr v mv,cross R mr w mw]
    refine ⟨t,?_⟩
    change ip M u (V R) = _
    unfold V plus
    rw [symIP,ipAdd,symIP M (U R),t,right b (G.selfLink flat x b hb)]
  unfold F M at size
  rw [List.length_map] at size
  omega

#print axioms missingCount



theorem activeDistinct (flat : G.Flat) {x : α} {L : List (List α)}
    (cover : G.Cover x (fun y => decide (0 < G.codeg x y)) L) :
    L.Nodup := by
  have good : ∀ R ∈ L, G.Good x R := by
    intro R m
    obtain ⟨a,ma,_,rfl⟩ := cover.1 R m
    have ha := G.memNbr.mp ma
    exact ⟨List.length_pos_of_mem (G.selfLink flat x a ha),
      (G.nbrUnique x).sublist List.filter_sublist,(G.blockCut flat ha).inside,
      G.blockZero flat ha⟩
  apply (G.separateFacts L good _).1
  intro i
  by_cases h : i ∈ G.nbrs x
  · rw [cover.2.1 i h]
    dsimp only
    cases decide (0 < G.codeg x i) <;> decide
  · rw [totalEq (g := fun _ => 0) (by
      intro T m
      have n : i ∉ T := fun k => h ((good T m).inside k)
      simp [n]),constantSum];simp

structure Profile (x a b : α) : Prop where
  degree : G.deg x = 16
  small : G.V.length ≤ 61
  ha : G.adj x a
  hb : G.adj x b
  actA : 0 < G.codeg x a
  actB : 0 < G.codeg x b
  ne : G.block x a ≠ G.block x b
  cover : G.Cover x (fun y => decide (0 < G.codeg x y)) [G.block x a,G.block x b]
  low : 5 ≤ (G.block x a).length
  order : (G.block x a).length ≤ (G.block x b).length

theorem swapCover {x : α} {A B : List α}
    (c : G.Cover x (fun y => decide (0 < G.codeg x y)) [B,A]) :
    G.Cover x (fun y => decide (0 < G.codeg x y)) [A,B] := by
  refine ⟨fun R m => c.1 R (by simpa [or_comm] using m),?_,?_⟩
  · intro y m;simpa [total,Nat.add_comm] using c.2.1 y m
  · simpa [Nat.add_comm] using c.2.2

theorem getProfile (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (base : α) (high : 16 ≤ G.deg base) (small : G.V.length ≤ 61) :
    ∃ x a b, G.Profile x a b := by
  have cap : G.deg base < 20 := by
    apply Nat.lt_of_not_ge;intro h
    have := G.degreeTwenty63 flat conn odd base h;omega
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
  have a5 : 5 ≤ (G.block x a).length := by omega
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

#print axioms getProfile


theorem shapes (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b : α} (P : G.Profile x a b) :
    ((G.block x a).length + (G.block x b).length = 14 ∧
      ((G.block x a).length = 5 ∨ (G.block x a).length = 7)) ∨
    ((G.block x a).length = 5 ∧ (G.block x b).length = 7 ∧
      8 ≤ (G.missed x (G.block x a)).length ∧ (G.missed x (G.block x a)).length ≤ 9 ∧
      43 ≤ (G.exterior x).length ∧ G.V.length = 61) := by
  have r := P.degree
  have n := P.small
  have l := P.low
  have o := P.order
  have := G.distanceBound x
  have := G.blockOdd flat x a P.ha
  have := G.blockOdd flat x b P.hb
  have p := G.fourBlocks flat conn odd (by omega) P.cover
  have m := G.missingCount flat conn odd P.ha P.hb P.actB P.ne P.cover
  simp at p m
  have := G.fiveBound flat conn P.ha (by omega) P.actA
  omega

#print axioms shapes
end PC90318.Graph
