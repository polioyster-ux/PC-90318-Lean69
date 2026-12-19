import Six67
namespace PC90318.Graph
open Walsh
variable {α : Type} (G : Graph α) [DecidableEq α]

theorem threeMissTwelve (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b c : α} (ha : G.adj x a) (hb : G.adj x b) (hc : G.adj x c)
    (act : 0 < G.codeg x b) (actc : 0 < G.codeg x c)
    (ab : G.block x a ≠ G.block x b) (ac : G.block x a ≠ G.block x c)
    (bc : G.block x b ≠ G.block x c) (three : (G.block x b).length = 3) :
    12 ≤ (G.missed x (G.block x a)).length := by
  let M := G.missed x (G.block x a)
  have ex (d) (md : d ∈ M) : G.ext x d := G.memExt.mp (List.mem_filter.mp md).1
  have count (y) (my : y ∈ G.block x b) : 4 ≤ total M (fun d => (G.adj y d).toNat) := by
    have xy := G.memNbr.mp (List.mem_filter.mp my).1
    have eq := G.sameBlock flat hb my
    have ya : G.block x y ≠ G.block x a := by rw [eq];exact Ne.symm ab
    have even := G.outsideGram flat conn odd ha xy xy ya ya
    simp [ip] at even
    let D := (M.filter (G.adj y)).filter (mix G.adj (G.block x c))
    have cross (z) (mz : z ∈ G.block x c) :
        total D (fun d => (G.adj z d).toNat) % 2 = 1 := by
      have xz := G.memNbr.mp (List.mem_filter.mp mz).1
      have e := G.sameBlock flat hc mz
      have h := G.outsideGram flat conn odd ha xy xz ya (by rw [e];exact Ne.symm ac)
      simp [ip,eq,e,Ne.symm bc] at h
      unfold D;rw [sumFiltered]
      rw [totalEq (g := fun d => (G.adj z d).toNat) (by
        intro d md;cases u : G.adj z d with
        | false => simp [u]
        | true => simp [G.inBit flat hc mz (ex d (List.mem_filter.mp md).1) u,u])]
      rw [crossFilter _ _ (G.adj z)];exact h
    have parity : D.length % 2 = 1 := by
      have q := modEq (L := G.block x c)
        (f := fun z => total D (fun d => (G.adj z d).toNat)) (g := fun _ => 1) cross
      rw [swapTotal (G.block x c) D (fun z d => (G.adj z d).toNat),constantSum,
        Nat.mul_one,G.blockOdd flat x c hc] at q
      have t := modEq (L := D) (f := G.hits (G.block x c)) (g := fun _ => 1) (by
        intro d md
        have u := (List.mem_filter.mp md).2
        unfold hits;rw [← mixEval,u];rfl)
      rw [constantSum,Nat.mul_one] at t
      exact t.symm.trans q
    have notOne : D.length ≠ 1 := by
      intro h
      obtain ⟨d,l⟩ := List.length_eq_one_iff.mp h
      have m : d ∈ D := by rw [l];simp
      obtain ⟨z,mz,no⟩ := G.absentLabel flat hc actc
        (ex d (List.mem_filter.mp (List.mem_filter.mp m).1).1)
      have := cross z mz
      simp [l,total,no] at this
    have le : D.length ≤ (M.filter (G.adj y)).length := List.length_filter_le _ _
    rw [filterSum M (G.adj y)] at le;unfold M at *;omega
  have t := sumLe (G.block x b) (fun _ => 4)
    (fun y => total M (fun d => (G.adj y d).toNat)) count
  rw [constantSum,three,swapTotal (G.block x b) M (fun y d => (G.adj y d).toNat)] at t
  have le : total M (G.hits (G.block x b)) ≤ total M (fun _ => 1) := by
    apply sumLe;intro d md
    have h := G.partialHit flat hb act (ex d md)
    have := G.oddHit flat hb (ex d md)
    omega
  rw [constantSum] at le;unfold hits M at *;omega

#print axioms threeMissTwelve



theorem smallMiss67 (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (small : G.V.length ≤ 67) {x a : α} (r : G.deg x = 16)
    (ha : G.adj x a) (act : 0 < G.codeg x a) (low : (G.block x a).length ≤ 5) :
    (G.missed x (G.block x a)).length + 39 ≤ (G.exterior x).length ∧
    (G.missed x (G.block x a)).length ≤ 11 := by
  have := G.distanceBound x
  have := G.blockLarge flat ha act
  have := G.blockOdd flat x a ha
  have := G.threeBound flat conn ha act
  have := G.five39 flat conn ha r odd act
  omega

theorem fewerThanFourActive (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (small : G.V.length ≤ 67) {x : α} (r : G.deg x = 16) {L : List (List α)}
    (cover : G.Cover x (fun y => decide (0 < G.codeg x y)) L)
    (sizes : ∀ R ∈ L, R.length % 2 = 1 ∧ 3 ≤ R.length) : L.length ≤ 3 := by
  apply Nat.le_of_not_gt; intro many
  have tl : L.flatten.length ≤ G.deg x := by rw [cover.2.2];exact List.length_filter_le _ _
  obtain ⟨B,mb,minB⟩ := leastBlock L (by omega)
  have f := sizeEstimates L B.length (fun u m => ⟨(sizes u m).1,minB u m⟩)
  have := Nat.mul_le_mul_left B.length (show 4 ≤ L.length by omega)
  have bs := sizes B mb
  have b3 : B.length = 3 := by omega
  let K := L.erase B
  have len : K.length + 1 = L.length := by unfold K;rw [List.length_erase_of_mem mb];omega
  obtain ⟨A,ma,minA⟩ := leastBlock K (by omega)
  have incl : K ⊆ L := List.erase_subset
  have l : B.length + K.flatten.length = L.flatten.length := by
    have t := (List.perm_cons_erase mb).flatten.length_eq
    have e : (instBEqOfDecidableEq (α := List α)) = (inferInstance : BEq (List α)) := by
      have ext (p q : BEq (List α)) (h : ∀ i j, p.beq i j = q.beq i j) : p = q := by
        cases p;cases q;congr;funext i j;exact h i j
      apply ext;intro i j;apply Bool.eq_iff_iff.mpr
      change decide (i = j) = true ↔ (i == j) = true
      simp
    rw [e] at t
    simpa [K] using t.symm
  have g := sizeEstimates K A.length (fun u m => ⟨(sizes u (incl m)).1,minA u m⟩)
  have := Nat.mul_le_mul_left A.length (show 3 ≤ K.length by omega)
  have a5 : A.length ≤ 5 := by omega
  have nd := G.activeDistinct flat cover
  have ab : A ≠ B := by intro e;subst A;exact nd.not_mem_erase ma
  have p : 0 < (K.erase A).length := by rw [List.length_erase_of_mem ma];omega
  obtain ⟨C,mc⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp p)
  have ac : A ≠ C := by intro e;subst C;exact (nd.erase B).not_mem_erase mc
  have mk : C ∈ K := List.erase_subset mc
  have bc : B ≠ C := by intro e;subst C;exact nd.not_mem_erase mk
  obtain ⟨a,xa,aa,rfl⟩ := cover.1 A (incl ma)
  obtain ⟨b,xb,ba,rfl⟩ := cover.1 B mb
  obtain ⟨c,xc,ca,rfl⟩ := cover.1 C (incl mk)
  have ha := G.memNbr.mp xa
  have := G.threeMissTwelve flat conn odd ha (G.memNbr.mp xb) (G.memNbr.mp xc) ba ca ab ac bc b3
  have := G.smallMiss67 flat conn odd small r ha aa a5
  omega






def LastShapes (x : α) (L : List (List α)) : Prop :=
  L = [] ∨ ∃ A B, (L = [A,B] ∨ L = [B,A]) ∧
    ((A.length + B.length = 14 ∧ (A.length = 3 ∨ A.length = 5 ∨ A.length = 7)) ∨
     (A.length + B.length = 10 ∧ (A.length = 3 ∨ A.length = 5) ∧
        G.V.length = 67 ∧ 49 ≤ (G.exterior x).length ∧
        10 ≤ (G.missed x A).length ∧ (G.missed x A).length ≤ 11)) ∧ A.length ≤ B.length

theorem twoShapes67 (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (small : G.V.length ≤ 67) {x : α} (r : G.deg x = 16) {A B : List α}
    (cover : G.Cover x (fun y => decide (0 < G.codeg x y)) [A,B]) (ord : A.length ≤ B.length) :
    (A.length + B.length = 14 ∧ (A.length = 3 ∨ A.length = 5 ∨ A.length = 7)) ∨
    (A.length + B.length = 10 ∧ (A.length = 3 ∨ A.length = 5) ∧
        G.V.length = 67 ∧ 49 ≤ (G.exterior x).length ∧
        10 ≤ (G.missed x A).length ∧ (G.missed x A).length ≤ 11) := by
  obtain ⟨a,ma,act,rfl⟩ := cover.1 A (by simp)
  obtain ⟨b,mb,actb,rfl⟩ := cover.1 B (by simp)
  have ha := G.memNbr.mp ma
  have hb := G.memNbr.mp mb
  have ne : G.block x a ≠ G.block x b := by
    have := G.activeDistinct flat cover
    simpa using this
  have p := G.fourBlocks flat conn odd (by omega) cover
  have m := G.missingCount flat conn odd ha hb actb ne cover
  simp at p m
  have := G.distanceBound x
  have := G.blockLarge flat ha act
  have := G.blockOdd flat x a ha
  have := G.blockOdd flat x b hb
  by_cases large : (G.block x a).length + (G.block x b).length = 14
  · omega
  have low : (G.block x a).length ≤ 5 := by omega
  have cap := G.smallMiss67 flat conn odd small r ha act low
  by_cases six : (G.block x a).length + (G.block x b).length = 12
  · have four : (G.inactive x).length = 4 := by
      have e := splitFilter (G.nbrs x) (fun _ => true) (fun i => decide (0 < G.codeg x i))
      rw [List.filter_eq_self.mpr (show ∀ i ∈ G.nbrs x, true = true by simp)] at e
      simp at e
      have h := cover.2.2
      simp at h
      unfold deg at r
      unfold inactive;omega
    exact False.elim (G.excludeSix67 flat conn odd (x := x) (a := a) (b := b)
      ⟨r,small,ha,hb,act,actb,ne,cover,low,four,cap.2,ord⟩)
  omega

theorem residual67 (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (order : 3 < G.V.length) (small : G.V.length ≤ 67) :
    ∃ x L, G.deg x = 16 ∧ G.Cover x (fun y => decide (0 < G.codeg x y)) L ∧ G.LastShapes x L := by
  obtain ⟨x,L,c,even,sizes,_⟩ := G.blockSelection flat odd
  have r := G.residual16 flat conn odd order (by omega) x
  refine ⟨x,L,r,c,?_⟩
  have := G.fewerThanFourActive flat conn odd small r c sizes
  match L with
  | [] => exact .inl rfl
  | [A,B] =>
    by_cases h : A.length ≤ B.length
    · exact .inr ⟨A,B,.inl rfl,G.twoShapes67 flat conn odd small r c h,h⟩
    exact .inr ⟨B,A,.inr rfl,G.twoShapes67 flat conn odd small r (G.swapCover c) (by omega),by omega⟩
  | [_] | [_,_,_] | _::_::_::_::_ => simp at even this
#print axioms residual67
#check residual67

