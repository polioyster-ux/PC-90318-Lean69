import Bounds
namespace PC90318.Graph
open Walsh
variable {α : Type} [DecidableEq α]

theorem saturated {I T : List α} (nd : I.Nodup) (nt : T.Nodup)
    (par : I.length % 2 = 0) (len : T.length + 2 = I.length) {z : α} (mz : z ∈ I)
    (V : α → Vec α) (L : Vec α)
    (gram : ∀ b ∈ T, ∀ c ∈ T, ip I (V b) (V c) = (decide (b ≠ c)).toNat)
    (hit : ∀ b ∈ T, ip I L (V b) = 1)
    (off : ∀ b ∈ T, V b z = false)
    (even : ∀ b ∈ T, ip I (fun _ => true) (V b) = 0)
    (u : Vec α) (ann : ∀ b ∈ T, ip I u (V b) = 0)
    (uz : ip I u (delta z) = 0) (ue : ip I u (fun _ => true) = 0)
    (w : Vec α) : ip I u w = 0 := by
  let U := fun b => plus (V b) L
  have pair (b) (mb : b ∈ T) (c) (mc : c ∈ T) :
      ip I (U b) (V c) = (decide (b = c)).toNat := by
    unfold U plus
    rw [ipAdd,gram b mb c mc,hit c mc]
    by_cases h : b = c <;> simp [h]
  let B := T.map (fun b => (U b,V b))
  have f : Flag I B := flagDual nt U V pair
  let e : Vec α := fun _ => true
  have h : Flag I ((e,delta z)::(delta z,e)::B) := by
    refine ⟨?_,?_,?_,?_,f⟩
    · rw [symIP];exact atDelta nd mz e
    · intro p mp
      rcases List.mem_cons.mp mp with rfl|m
      · simp [ip,e,constantSum,par]
      obtain ⟨b,mb,rfl⟩ := List.mem_map.mp m
      exact even b mb
    · exact atDelta nd mz e
    · intro p mp
      obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mp
      exact (atDelta nd mz (V b)).trans (by simp [off b mb])
  by_cases a : ip I u w = 0
  · exact a
  have one : ip I u w = 1 := by unfold ip at *;omega
  have bad : Flag I ((u,w)::(e,delta z)::(delta z,e)::B) := by
    refine ⟨one,?_,h⟩
    intro p mp
    rcases List.mem_cons.mp mp with rfl|m
    · exact uz
    rcases List.mem_cons.mp m with rfl|m
    · exact ue
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp m
    exact ann b mb
  have := triBound nd bad
  simp [B] at this;omega

variable (G : Graph α)

theorem noExtra (flat : G.Flat) {x a z c : α}
    (size : (G.block x a).length = 5) (mz : z ∈ G.block x a)
    (miss : ∀ b ∈ G.triCols x (G.block x a), G.adj b z = false)
    (r : G.deg x = 16) (sat : (G.triCols x (G.block x a)).length = 14)
    (ec : G.ext x c) (cz : G.adj c z = false) (one : G.hits (G.block x a) c = 1) : False := by
  let I := G.nbrs x
  let R := G.block x a
  let T := G.triCols x R
  let L := G.link x a
  let E : Vec α := fun _ => true
  have nd := G.nbrUnique x
  have nt : T.Nodup := (G.unique.sublist List.filter_sublist).sublist List.filter_sublist
  have zi : z ∈ I := (List.mem_filter.mp mz).1
  have facts (b) (mb : b ∈ T) : G.ext x b ∧ G.hits R b = 3 :=
    ⟨G.memExt.mp (List.mem_filter.mp mb).1,of_decide_eq_true (List.mem_filter.mp mb).2⟩
  have ev (b) (eb : G.ext x b) : ip I E (G.adj b) = 0 := by
    simp only [ip,I,E,Bool.true_and]
    rw [G.sumNbr x (G.adj b)]
    exact flat.1 _ _ eb.1.symm
  have readL (b) : ip I L (G.adj b) = G.hits R b % 2 := by
    rw [G.hitRow];unfold R block;rw [crossFilter _ _ (G.adj b)];rfl
  have hit (b) (mb : b ∈ T) : ip I L (G.adj b) = 1 := by rw [readL,(facts b mb).2]
  have gram (b) (mb : b ∈ T) (d) (md : d ∈ T) :
      ip I (G.adj b) (G.adj d) = (decide (b ≠ d)).toNat := by
    obtain ⟨eb,hb⟩ := facts b mb
    obtain ⟨ed,hd⟩ := facts d md
    by_cases h : b = d
    · subst d;simpa [ip,E] using ev b eb
    have p := G.commonThree size hb hd
    have t := G.overlap flat eb.1 ed.1 h
    dsimp only at t
    simp [h,ip,I];omega
  have finish := saturated nd nt (by change G.deg x % 2 = 0;omega)
    (by change (G.triCols x (G.block x a)).length + 2 = G.deg x;omega)
    zi G.adj L gram hit miss (fun b mb => ev b (facts b mb).1)
  let S := T.filter (fun b => decide (ip I (G.adj c) (G.adj b) = 0))
  have sub : S ⊆ T := List.filter_sublist.subset
  let u := plus (G.adj c) (mix G.adj S)
  have ann (b) (mb : b ∈ T) :
      ip I u (G.adj b) = (S.length + 1) % 2 := by
    unfold u plus;rw [ipAdd,mixIP]
    have t : total S (fun d => ip I (G.adj d) (G.adj b)) +
        total S (fun d => (decide (d = b)).toNat) = S.length := by
      rw [← total_add]
      refine Eq.trans (totalEq (g := fun _ => 1) ?_) (by simp [constantSum])
      intro d md;rw [gram d (sub md) b mb]
      by_cases h : d = b <;> simp [h]
    rw [countOne S (nt.sublist List.filter_sublist) b] at t
    by_cases h : ip I (G.adj c) (G.adj b) = 0
    · have m : b ∈ S := List.mem_filter.mpr ⟨mb,by simp [h]⟩
      simp [m] at t;omega
    have m : b ∉ S := by simp [S,h]
    have q : ip I (G.adj c) (G.adj b) < 2 := Nat.mod_lt _ (by decide)
    simp [m] at t;omega
  have uz : ip I u (delta z) = 0 := by
    unfold u plus;rw [ipAdd,mixIP,symIP I (G.adj c),atDelta nd zi,cz]
    rw [totalEq (L := S) (g := fun _ => 0) (by
      intro b mb;rw [symIP,atDelta nd zi,miss b (sub mb)];rfl)]
    simp [constantSum]
  have ue : ip I u E = 0 := by
    unfold u plus;rw [ipAdd,mixIP,symIP I (G.adj c),ev c ec]
    rw [totalEq (L := S) (g := fun _ => 0) (by
      intro b mb;rw [symIP,ev b (facts b (sub mb)).1])]
    simp [constantSum]

  have si : S.length % 2 = 1 := by
    by_cases h : S.length % 2 = 1
    · exact h
    let d := plus L (delta z)
    have lz : L z = true := (List.mem_filter.mp mz).2
    have le : ip I L E = 1 := by
      have n : (I.filter L).length = 5 := size
      rw [filterSum] at n
      simp only [ip,E,Bool.and_true,n]
    have ll : ip I L L = 1 := by simpa [ip,E] using le
    have az (b) (mb : b ∈ T) : ip I (plus u d) (G.adj b) = 0 := by
      unfold d plus;rw [ipAdd,ipAdd,ann b mb,hit b mb,atDelta nd zi,miss b mb]
      simp;omega
    have dz : ip I (plus u d) (delta z) = 0 := by
      unfold d plus;rw [ipAdd,uz,ipAdd,symIP I L,atDelta nd zi,atDelta nd zi]
      simp [lz,delta]
    have de : ip I (plus u d) E = 0 := by
      unfold d plus;rw [ipAdd,ue,ipAdd,le,atDelta nd zi];simp [E]
    have bad : ip I (plus u d) L = 0 := finish _ az dz de L
    unfold d u plus at bad
    rw [ipAdd,ipAdd,ipAdd,ll,atDelta nd zi,lz,mixIP,symIP I (G.adj c),readL] at bad
    rw [totalEq (L := S) (g := fun _ => 1) (by
      intro b mb;rw [symIP,hit b (sub mb)]),constantSum] at bad
    change G.hits R c = 1 at one
    simp [one] at bad;omega
  obtain ⟨v,mv,vc⟩ := G.hitsPos.mp (show 0 < G.hits R c by unfold R;omega)
  have vi : v ∈ I := (List.mem_filter.mp mv).1
  have bad : ip I u (delta v) = 0 := finish u (fun b mb => (ann b mb).trans (by omega)) uz ue _
  rw [symIP,atDelta nd vi] at bad
  have off : (mix G.adj S v).toNat = 0 := by
    rw [mixEval,totalEq (L := S) (g := fun _ => 0) ?_,constantSum,Nat.mul_zero]
    intro b mb
    obtain ⟨eb,hb⟩ := facts b (sub mb)
    have bc : c ≠ b := by intro e;subst b;unfold R at hb;omega
    have t : ip I (G.adj c) (G.adj b) = 0 := of_decide_eq_true (List.mem_filter.mp mb).2
    cases bv : G.adj b v with
    | false => rfl
    | true =>
      have p := (positiveBit I (fun i => G.adj c i && G.adj b i)).mpr ⟨v,vi,by simp [bv,G.rev vc]⟩
      have q := G.overlap flat ec.1 eb.1 bc
      dsimp only at q;unfold ip I at t;unfold I at p;omega
  cases h : mix G.adj S v <;> simp [u,plus,h,G.rev vc] at bad off

#print axioms noExtra



theorem strictTriple (flat : G.Flat) (conn : G.Connected) {x a b : α}
    (ha : G.adj x a) (act : 0 < G.codeg x a) (size : (G.block x a).length = 5)
    (r : G.deg x = 16) (eb : G.ext x b) (three : G.hits (G.block x a) b = 3) :
    (G.triCols x (G.block x a)).length ≤ 13 := by
  obtain ⟨j,z,xj,mz,jz,miss,_⟩ := G.star flat ha size eb three
  obtain ⟨bound,le⟩ := G.starBounds flat ha size eb three
  apply Nat.le_of_not_gt; intro large
  have sat : (G.triCols x (G.block x a)).length = 14 := by omega
  let R := G.block x a
  have t : total (G.exterior x) (G.hits R) ≤
      3 * (G.triCols x R).length + total (G.exterior x) (fun c => (G.adj z c).toNat) := by
    unfold triCols;rw [filterSum,← timesSum,← total_add]
    apply sumLe;intro c mc
    have ec := G.memExt.mp mc
    by_cases zero : G.hits R c = 0
    · simp [zero]
    have p := G.partialHit flat ha act ec
    have u := G.oddHit flat ha ec (Nat.pos_of_ne_zero zero)
    by_cases h : G.hits R c = 3
    · simp [h]
    have one : G.hits R c = 1 := by unfold R at *;omega
    cases cz : G.adj c z with
    | true => simp [one,G.rev cz]
    | false => exact False.elim (G.noExtra flat size mz miss r sat ec cz one)
  have e := G.incidence flat conn (R := G.block x a)
    (fun i mi => G.memNbr.mp (List.mem_filter.mp mi).1)
  rw [size,r] at e
  have q := G.outerCount (G.memNbr.mp (List.mem_filter.mp mz).1)
  rw [← G.regular flat conn x z] at q
  unfold R at t;omega

theorem five39 (flat : G.Flat) (conn : G.Connected) {x a : α} (ha : G.adj x a)
    (r : G.deg x = 16) (odd : G.V.length % 2 = 1) (act : 0 < G.codeg x a) (size : (G.block x a).length = 5) :
    (G.missed x (G.block x a)).length + 39 ≤ (G.exterior x).length := by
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
    have split := G.splitMiss flat ha (fun _ => 1)
    simp only [constantSum,Nat.mul_one] at split
    have res := G.width flat conn odd (G.blockCut flat ha)
    have cap := G.strictTriple flat conn ha act size r (G.memExt.mp mb) h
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

#print axioms five39
