import Missing

namespace PC90318.Graph
open Walsh
variable {α : Type} (G : Graph α) [DecidableEq α]

def both (x a b : α) := (G.selected x (G.block x a)).filter (mix G.adj (G.block x b))

theorem bothSwap (x a b : α) : G.both x a b = G.both x b a := by
  unfold both selected
  rw [List.filter_filter,List.filter_filter]
  apply List.filter_congr;intro i _;simp [Bool.and_comm]

theorem inBit (flat : G.Flat) {x b y c : α} (hb : G.adj x b) (my : y ∈ G.block x b)
    (ec : G.ext x c) (yc : G.adj y c) : mix G.adj (G.block x b) c := by
  have p := G.oddHit flat hb ec (G.hitsPos.mpr ⟨y,my,yc⟩)
  unfold hits at p; rw [← mixEval] at p;simpa using p

theorem restrictBoth (flat : G.Flat) {x a b y : α} (hb : G.adj x b)
    (my : y ∈ G.block x b) (f : Vec α) :
    ip (G.both x a b) (G.adj y) f = ip (G.selected x (G.block x a)) (G.adj y) f := by
  unfold both ip
  rw [sumFiltered]
  congr 1;apply totalEq;intro i mi
  cases h : G.adj y i with
  | false => simp
  | true => rw [if_pos (G.inBit flat hb my (G.memExt.mp (List.mem_filter.mp mi).1) h)]

theorem jointGram (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b y z : α} (ha : G.adj x a) (hb : G.adj x b)
    (ab : G.block x a ≠ G.block x b) (my : y ∈ G.block x b) (hz : G.adj x z) :
    ip (G.both x a b) (G.adj y) (G.adj z) =
      ((decide (y = z)).toNat + (decide (z ∈ G.block x a)).toNat) % 2 := by
  have ny : y ∉ G.block x a :=
    fun m => ab ((G.sameBlock flat ha m).symm.trans (G.sameBlock flat hb my))
  have nd : (G.block x a).Nodup := (G.nbrUnique x).sublist List.filter_sublist
  rw [G.restrictBoth flat hb my,G.cutGram flat conn odd (G.blockCut flat ha)
      (G.memNbr.mp (List.mem_filter.mp my).1) hz]
  unfold multiplicity
  rw [countOne _ nd y,countOne _ nd z];simp [ny]

theorem jointSame (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b y z : α} (ha : G.adj x a) (hb : G.adj x b)
    (ab : G.block x a ≠ G.block x b) (my : y ∈ G.block x b) (mz : z ∈ G.block x b) :
    ip (G.both x a b) (G.adj y) (G.adj z) = (decide (y = z)).toNat := by
  have nz : z ∉ G.block x a :=
    fun m => ab ((G.sameBlock flat ha m).symm.trans (G.sameBlock flat hb mz))
  rw [G.jointGram flat conn odd ha hb ab my (G.memNbr.mp (List.mem_filter.mp mz).1)]
  cases decide (y = z) <;> simp [nz]

theorem jointCross (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b y z : α} (ha : G.adj x a) (hb : G.adj x b)
    (ab : G.block x a ≠ G.block x b) (my : y ∈ G.block x b) (mz : z ∈ G.block x a) :
    ip (G.both x a b) (G.adj y) (G.adj z) = 1 := by
  have ne : y ≠ z := by
    intro e;subst z;exact ab ((G.sameBlock flat ha mz).symm.trans (G.sameBlock flat hb my))
  rw [G.jointGram flat conn odd ha hb ab my (G.memNbr.mp (List.mem_filter.mp mz).1)]
  simp [ne,mz]

theorem jointTriple (flat : G.Flat) {x a b y z k : α} (ha : G.adj x a) (hb : G.adj x b)
    (ab : G.block x a ≠ G.block x b) (my : y ∈ G.block x b) (mz : z ∈ G.block x a)
    (mk : k ∈ G.block x b) (ne : y ≠ k) :
    ip (G.both x a b) (G.adj y) (G.meet z k) = 0 := by
  have xy := G.memNbr.mp (List.mem_filter.mp my).1
  have xz := G.memNbr.mp (List.mem_filter.mp mz).1
  have xk := G.memNbr.mp (List.mem_filter.mp mk).1
  have zy : z ≠ y := by
    intro e;subst z;exact ab ((G.sameBlock flat ha mz).symm.trans (G.sameBlock flat hb my))
  have zk : z ≠ k := by
    intro e;subst z;exact ab ((G.sameBlock flat ha mz).symm.trans (G.sameBlock flat hb mk))
  have h := G.oddTriple flat x z k y xz xk xy zk zy.symm ne
  simp only [triple,Bool.and_assoc] at h
  change total G.V (fun i => (G.adj y i && G.meet z k i).toNat) % 2 = 1 at h
  rw [G.splitRows xy (G.meet z k)] at h
  have m : G.meet z k x = true := by unfold meet;rw [G.sym z x,G.sym k x];simp [xz,xk]
  have zero : total (G.nbrs x) (fun i => (G.adj y i && G.meet z k i).toNat) = 0 := by
    rw [totalEq (g := fun _ => 0) (by
      intro i mi
      cases h1 : G.adj y i with
      | false => simp
      | true =>
        cases h2 : G.adj z i with
        | false => simp [meet,h2]
        | true =>
          have l := G.sameColumn flat ha xz xy (G.memNbr.mp mi) h2 h1
          have t : y ∈ G.block x a := List.mem_filter.mpr ⟨G.memNbr.mpr xy,
            l.symm.trans (List.mem_filter.mp mz).2⟩
          exact False.elim (ab ((G.sameBlock flat ha t).symm.trans (G.sameBlock flat hb my)))),
      constantSum,Nat.mul_zero]
  rw [zero,m] at h
  rw [G.restrictBoth flat hb my]
  unfold ip selected
  rw [sumFiltered,totalEq (g := fun i => (G.adj y i && G.meet z k i).toNat) (by
    intro i mi
    cases t : G.adj z i with
    | false => simp [meet,t]
    | true => rw [if_pos (G.inBit flat ha mz (G.memExt.mp mi) t)])]
  simp only [Bool.toNat_true] at h;omega



def productRow (y z : α) : Vec α := fun i => !G.adj y i && !G.adj z i

theorem productOrth (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b y z k : α} (ha : G.adj x a) (hb : G.adj x b)
    (ab : G.block x a ≠ G.block x b) (my : y ∈ G.block x b) (mz : z ∈ G.block x a)
    (mk : k ∈ G.block x b) :
    ip (G.both x a b) (G.productRow y z) (G.adj k) = 0 := by
  let L := G.both x a b
  have one : ip L (fun _ => true) (G.adj k) = 1 := by
    have e := G.jointSame flat conn odd ha hb ab mk mk
    simpa [ip,L] using e
  have cross : ip L (G.adj z) (G.adj k) = 1 :=
    (symIP _ _ _).trans (G.jointCross flat conn odd ha hb ab mk mz)
  have gram : ip L (G.adj y) (G.adj k) = (decide (y = k)).toNat :=
    G.jointSame flat conn odd ha hb ab my mk
  have triple : ip L (G.meet y z) (G.adj k) = (decide (y = k)).toNat := by
    by_cases h : y = k
    · subst y
      have e : ip L (G.meet k z) (G.adj k) = ip L (G.adj z) (G.adj k) := by
        unfold ip;congr 1;apply totalEq;intro i _
        unfold meet;cases G.adj k i <;> simp
      simp [e,cross]
    · have t := G.jointTriple flat ha hb ab my mz mk h
      simpa only [ip,meet,Bool.and_assoc,h,decide_false,Bool.toNat_false,L] using t
  have eq : G.productRow y z = fun i =>
      ((true ^^ G.adj z i) ^^ G.adj y i) ^^ G.meet y z i := by
    funext i;unfold productRow meet;cases G.adj y i <;> cases G.adj z i <;> rfl
  change ip L _ _ = _
  rw [eq,ipAdd,ipAdd,ipAdd,one,cross,gram,triple]
  cases decide (y = k) <;> rfl

#print axioms productOrth

omit [DecidableEq α] in
theorem productSwap (y z : α) : G.productRow z y = G.productRow y z := by
  funext i;unfold productRow;rw [Bool.and_comm]

theorem stacked (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b : α} (ha : G.adj x a) (hb : G.adj x b) (ab : G.block x a ≠ G.block x b) :
    ∃ B, Flag (G.both x a b) B ∧ B.length + 1 = (G.block x a).length + (G.block x b).length ∧
      ∀ y ∈ G.block x b, ∀ z ∈ G.block x a, ∀ p ∈ B,
        ip (G.both x a b) (G.productRow y z) p.2 = 0 := by
  let L := G.both x a b
  let A := (G.block x a).erase a
  let V := fun i => plus (G.adj i) (G.adj a)
  let F := (G.block x b).map (fun i => (G.adj i,G.adj i))
  let H := A.map (fun i => (G.adj i,V i))
  have ma := G.selfLink flat x a ha
  have nd : (G.block x a).Nodup := (G.nbrUnique x).sublist List.filter_sublist
  have s (i) (mi : i ∈ A) : i ∈ G.block x a := List.erase_subset mi
  have f : Flag L F := by
    apply flagDual ((G.nbrUnique x).sublist List.filter_sublist)
    intro i mi j mj;exact G.jointSame flat conn odd ha hb ab mi mj
  have h : Flag L H := by
    apply flagDual (nd.erase a)
    intro i mi j mj
    have ne : a ≠ i := by intro e;subst i;exact nd.not_mem_erase mi
    unfold L V plus
    rw [G.bothSwap,symIP,ipAdd,G.jointSame flat conn odd hb ha ab.symm (s j mj) (s i mi),
        G.jointSame flat conn odd hb ha ab.symm ma (s i mi)]
    simp only [ne,decide_false,Bool.toNat_false,Nat.add_zero]
    by_cases eq : i = j <;> simp [eq,Ne.symm]
  refine ⟨F ++ H,triJoin f h ?_,?_,?_⟩
  · intro p mp q mq
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mp
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mq
    change ip L (G.adj i) (V j) = 0
    unfold V plus L
    rw [symIP,ipAdd,symIP _ (G.adj j),symIP _ (G.adj a),
      G.jointCross flat conn odd ha hb ab mi (s j mj),G.jointCross flat conn odd ha hb ab mi ma]
  · simp [F,H,A,List.length_erase_of_mem ma]
    have := List.length_pos_of_mem ma;omega
  intro y my z mz p mp
  rcases List.mem_append.mp mp with m|m
  · obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
    exact G.productOrth flat conn odd ha hb ab my mz mi
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
  change ip L (G.productRow y z) (V i) = 0
  unfold L V plus
  rw [G.bothSwap,G.productSwap z y,symIP,ipAdd,symIP _ (G.adj i),symIP _ (G.adj a),
    G.productOrth flat conn odd hb ha ab.symm mz my (s i mi),
    G.productOrth flat conn odd hb ha ab.symm mz my ma]

#print axioms stacked



omit [DecidableEq α] in
theorem collide {L : List α} (nd : L.Nodup) (big : 4 < L.length) (u v : Vec α) :
    ∃ i ∈ L, ∃ j ∈ L, i ≠ j ∧ u i = u j ∧ v i = v j := by
  apply Classical.byContradiction;intro no
  let f := fun i => (u i,v i)
  have m : (L.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro i j mi mj ne e
    exact no ⟨i,mi,j,mj,ne,congrArg Prod.fst e,congrArg Prod.snd e⟩
  have t := sizeMono _ [(false,false),(false,true),(true,false),(true,true)] m (by
    intro w mw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mw
    unfold f;cases u i <;> cases v i <;> simp)
  simp at t;omega

theorem thirdDirection {L : List α} (nd : L.Nodup) (big : 4 < L.length)
    {B : List (Vec α × Vec α)}
    (sep : ∀ i ∈ L, ∀ j ∈ L, i ≠ j →
      ∃ q : Vec α, q i ≠ q j ∧ ∀ p ∈ B, ip L q p.2 = 0)
    (u v : Vec α) :
    ∃ q d : Vec α, ip L q d = 1 ∧ ip L u d = 0 ∧ ip L v d = 0 ∧
      ∀ p ∈ B, ip L q p.2 = 0 := by
  obtain ⟨i,mi,j,mj,ne,ui,vi⟩ := collide nd big u v
  obtain ⟨q,hq,ann⟩ := sep i mi j mj ne
  let d := plus (delta i) (delta j)
  have e (w : Vec α) : ip L w d = ((w i).toNat + (w j).toNat) % 2 := by
    unfold d plus;rw [symIP,ipAdd,atDelta nd mi,atDelta nd mj]
  refine ⟨q,d,?_,?_,?_,ann⟩
  · rw [e];cases h : q i <;> cases k : q j <;> simp [h,k] at hq ⊢
  · rw [e,ui];omega
  · rw [e,vi];omega

theorem extraThree {L : List α} (nd : L.Nodup) (big : 4 < L.length)
    {B : List (Vec α × Vec α)} (flag : Flag L B)
    (sep : ∀ i ∈ L, ∀ j ∈ L, i ≠ j →
      ∃ q : Vec α, q i ≠ q j ∧ ∀ p ∈ B, ip L q p.2 = 0) :
    B.length + 3 ≤ L.length := by
  obtain ⟨u,i,hi,_,_,a⟩ := thirdDirection nd big sep zeroV zeroV
  obtain ⟨v,j,hj,uj,_,b⟩ := thirdDirection nd big sep u zeroV
  obtain ⟨w,k,hk,uk,vk,c⟩ := thirdDirection nd big sep u v
  have e : Flag L ([(u,i),(v,j),(w,k)] ++ B) := by
    apply triJoin _ flag
    · intro p m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl
      · exact a
      · exact b
      · exact c
    · simp [Tri,hi,hj,hk,uj,uk,vk]
  have := triBound nd e
  simp at this;omega

#print axioms extraThree

end PC90318.Graph
