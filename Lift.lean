import DualCut
import Color
namespace PC90318.Graph
open Walsh Local12 SevenColor
namespace SevenColor

theorem sound {n : Nat} {P C : List Nat} (h : run n P C)
    (L : List Nat) (len : L.length = n) (nd : L.Nodup) (sub : L ⊆ P)
    (pairs : ∀ b ∈ L, ∀ c ∈ L, b ≠ c → Fast.both b c % 2 = 1) :
    ∃ D, good D ∧ ∀ z, z ∈ D ↔ z ∈ L ∨ z ∈ C := by
  induction n generalizing P C L with
  | zero =>
    have := List.length_eq_zero_iff.mp len
    subst L
    exact ⟨C,h,by simp⟩
  | succ n ih =>
    obtain ⟨b,mb,le⟩ := maximal L id (by omega)
    rw [run,List.all_eq_true] at h
    have incl : L.erase b ⊆ nextPool P b := by
      intro c mc
      have m := List.erase_subset mc
      have ne : c ≠ b := by intro e;subst c;exact nd.not_mem_erase mc
      have u : c ≤ b := le c m
      exact List.mem_filter.mpr ⟨sub m,by simp [pairs c m b mb ne,show c < b by omega]⟩
    obtain ⟨D,g,e⟩ := ih (h b (sub mb)) (L.erase b)
      (by rw [List.length_erase_of_mem mb];omega) (nd.erase b) incl
      (fun z mz w mw => pairs z (List.erase_subset mz) w (List.erase_subset mw))
    refine ⟨D,g,fun z => ?_⟩
    rw [e,(List.perm_cons_erase mb).mem_iff (a := z)]
    simp only [List.mem_cons,or_assoc,or_left_comm,or_comm]
end SevenColor
variable {α : Type} (G : Graph α) [DecidableEq α]

omit [DecidableEq α] in
theorem packCommon {R : List α} (sz : R.length = 7) (b c : α) :
    Fast.both (pack G.adj b R) (pack G.adj c R) = G.common R b c := by
  rw [Fast.bothEq,Local12.shared,Local12.overlap]
  have e : rows = List.range R.length ++ [7,8,9,10,11] := by rw [sz];decide
  rw [e,totalAppend]
  have h : pack G.adj b R < 2 ^ 7 := sz ▸ packBound G.adj b R
  have z (i : Nat) (hi : i ∈ [7,8,9,10,11]) : bit i (pack G.adj b R) = false := by
    apply Nat.testBit_lt_two_pow
    simp at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> omega
  rw [totalEq (L := [7,8,9,10,11]) (g := fun _ => 0)
    (by intro i mi; simp [z i mi]),constantSum,Nat.mul_zero,Nat.add_zero]
  have u := mapTotal (List.range R.length) (fun j => R.getD j b)
    (fun i => (G.adj i b && G.adj i c).toNat)
  rw [unpack] at u
  refine Eq.trans ?_ u.symm
  apply totalEq;intro i mi
  rw [packBit _ _ b _ (List.mem_range.mp mi),packBit _ _ b _ (List.mem_range.mp mi)]

omit [DecidableEq α] in
theorem packHits {R : List α} (sz : R.length = 7) (b : α) :
    Fast.fast (pack G.adj b R) = G.hits R b := by
  simpa [Fast.both,common,hits] using G.packCommon sz b b

theorem oppositeGram (flat : G.Flat) {x a v j : α} (ha : G.adj x a)
    (mv : v ∈ G.block x a) (xj : G.adj x j) (jv : G.adj j v) :
    ∀ i ∈ G.block x j, ∀ k ∈ G.block x j, G.common (G.block x a) i k % 2 = (decide (i ≠ k)).toNat := by
  let B := G.block x j
  let R := G.block x a
  have mj := G.selfLink flat x j xj

  have gram (i) (mi : i ∈ B) (k) (mk : k ∈ B) :
      ip R (G.adj i) (G.adj k) = (decide (i ≠ k)).toNat := by
    have xi := G.memNbr.mp (List.mem_filter.mp mi).1
    have xk := G.memNbr.mp (List.mem_filter.mp mk).1
    have ex : ∃ y ∈ R, G.adj y i := by
      by_cases h : i = j
      · subst i; exact ⟨v,mv,G.rev jv⟩
      obtain ⟨y,xy,yi,yj⟩ := (G.twoCols flat xj mi mj h).1
      have xv := G.memNbr.mp (List.mem_filter.mp mv).1
      exact ⟨y,List.mem_filter.mpr ⟨G.memNbr.mpr xy,
        (G.sameColumn flat ha xy xv xj yj (G.rev jv)).trans (List.mem_filter.mp mv).2⟩,yi⟩
    obtain ⟨y,my,yi⟩ := ex
    change i ∈ G.block x j at mi
    have t := G.linkClass flat xj xk xi mk
    rw [G.testIP x i k xk] at t
    unfold ip R
    rw [G.innerRestrict flat ha my xi yi]
    by_cases h : i = k
    · subst k;simp [mi,ip] at t ⊢;omega
    simp [mi,h,Ne.symm h,ip] at t ⊢
    omega

  intro i mi k mk
  rw [← gram i mi k mk];unfold ip common;congr 1;apply totalEq;intro y _
  rw [G.sym y i,G.sym y k]

theorem oppositeMem (flat : G.Flat) {x a j b : α} (ha : G.adj x a)
    (xj : G.adj x j) (ja : G.adj j a) (xb : G.adj x b)
    (h : 0 < G.hits (G.block x a) b) : b ∈ G.block x j := by
  obtain ⟨y,my,yb⟩ := G.hitsPos.mp h
  have xy := G.memNbr.mp (List.mem_filter.mp my).1
  have ex : ∃ k, G.adj x k ∧ G.adj k a ∧ G.adj k y := by
    by_cases t : a = y
    · exact ⟨j,xj,ja,t ▸ ja⟩
    exact (G.twoCols flat ha (G.selfLink flat x a ha) my t).1
  obtain ⟨k,xk,ka,ky⟩ := ex
  exact List.mem_filter.mpr ⟨G.memNbr.mpr xb,by
    rw [G.sameColumn flat xj xb xk xy (G.rev yb) ky,G.sameColumn flat xj xk xj ha ka ja]
    exact (List.mem_filter.mp (G.selfLink flat x j xj)).2⟩

theorem fastZero : ∀ z : Fin 128, Fast.fast z.val = 0 ↔ z.val = 0 := by decide +kernel

theorem colorExists (flat : G.Flat) {x a j : α} (ha : G.adj x a)
    (xj : G.adj x j) (ja : G.adj j a) (sz : (G.block x a).length = 7) :
    let q := fun b => pack G.adj b (G.block x a)
    ∃ D, SevenColor.good D ∧ ∀ z, z ∈ D ↔ z ∈ (G.block x j).map q := by
  intro q
  let B := G.block x j
  have len : B.length = 7 := (G.oppositeSize flat ha (G.selfLink flat x a ha) xj ja).trans sz
  have gram (b) (mb : b ∈ B) (c) (mc : c ∈ B) :
      Fast.both (q b) (q c) % 2 = (decide (b ≠ c)).toNat := by
    unfold q;rw [G.packCommon sz]
    exact G.oppositeGram flat ha (G.selfLink flat x a ha) xj ja b mb c mc
  have nd : B.Nodup := (G.nbrUnique x).sublist List.filter_sublist
  have inj : (B.map q).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ nd
    intro b c mb mc ne eq
    have t := gram b mb c mc
    rw [eq,gram c mc c mc] at t
    simp [ne] at t
  have sub : B.map q ⊆ SevenColor.pool := by
    intro z mz;obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mz
    have h : q b < 128 := by have t := packBound G.adj b (G.block x a);rw [sz] at t;exact t
    have t := gram b mb b mb
    simp [Fast.both] at t
    have ne : q b ≠ 0 := by
      have l := removeLength B b nd mb
      obtain ⟨c,mc⟩ := List.exists_mem_of_ne_nil (B.filter (· != b)) (List.length_pos_iff.mp (by omega))
      obtain ⟨m,n⟩ := List.mem_filter.mp mc
      have p := gram c m b mb
      simp at n
      intro e;simp [e,n,Fast.both] at p
      exact absurd p (by decide)
    simp [SevenColor.pool,h,t,ne]
  have pairs : ∀ b ∈ B.map q, ∀ c ∈ B.map q, b ≠ c → Fast.both b c % 2 = 1 := by
    intro u mu v mv ne
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mu
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp mv
    simp [gram b mb c mc,show b ≠ c from fun e => ne (congrArg q e)]
  obtain ⟨D,g,h⟩ := SevenColor.sound SevenColor.checked _ (by simp [len]) inj sub pairs
  exact ⟨D,g,by simpa using h⟩
def palette (D : List Nat) := D ++ (SevenColor.odds.filter fun z => D.all (SevenColor.ok z))

theorem paletteMem (flat : G.Flat) {x a j : α} (ha : G.adj x a)
    (xj : G.adj x j) (ja : G.adj j a) (sz : (G.block x a).length = 7)
    {D : List Nat} (matchesD : ∀ z, z ∈ D ↔ z ∈ (G.block x j).map (fun b => pack G.adj b (G.block x a)))
    {b : α} (mb : b ∈ G.family x) (h : 0 < G.hits (G.block x a) b) :
    pack G.adj b (G.block x a) ∈ palette D := by
  by_cases xb : G.adj x b
  · exact List.mem_append_left _ ((matchesD _).mpr (List.mem_map.mpr
      ⟨b,G.oppositeMem flat ha xj ja xb h,rfl⟩))
  obtain ⟨bx,p⟩ := G.memFamily.mp mb
  have eb : G.ext x b := ⟨bx,Bool.eq_false_iff.mpr xb,p⟩
  have l := packBound G.adj b (G.block x a)
  rw [sz] at l
  apply List.mem_append_right
  apply List.mem_filter.mpr
  refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr l,by simp [G.packHits sz,G.oddHit flat ha eb h]⟩,?_⟩
  rw [List.all_eq_true];intro z mz
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp ((matchesD z).mp mz)
  have xc := G.memNbr.mp (List.mem_filter.mp mc).1
  have ne : c ≠ b := by intro e;subst c;contradiction
  have t := G.innerOverlap flat ha xc bx ne
  have eq : Fast.both (pack G.adj b (G.block x a)) (pack G.adj c (G.block x a)) =
      total (G.block x a) (fun y => (G.adj c y && G.adj b y).toNat) := by
    rw [G.packCommon sz,G.commonSym];apply totalEq;intro i _
    rw [G.sym c i,G.sym b i]
  dsimp only at t
  rw [← eq] at t
  rcases t with zero|one
  · have u := (fastZero ⟨_,Nat.lt_of_le_of_lt Nat.and_le_left l⟩).mp zero
    dsimp only at u
    simp [SevenColor.ok,u]
  · simp [SevenColor.ok,one]

#print axioms colorExists
theorem cliqueCap (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x : α} (pos : 0 < G.deg x) (A : List α) (subA : A ⊆ G.family x) (ndA : A.Nodup)
    (meetA : ∀ b ∈ A, ∀ c ∈ A, 0 < G.common (G.nbrs x) b c) : A.length < G.deg x := by
  apply Nat.lt_of_not_ge;intro h
  let T := A.take (G.deg x)
  have size : T.length = G.deg x := by simp [T,Nat.min_eq_left h]
  have sub : T ⊆ A := List.take_sublist _ _ |>.subset
  have nd : T.Nodup := ndA.sublist (List.take_sublist _ _)
  let I := G.nbrs x
  have gram (b) (mb : b ∈ T) (c) (mc : c ∈ T) :
      ip I (G.adj b) (G.adj c) = (decide (b ≠ c)).toNat := by
    have u := subA (sub mb)
    have v := subA (sub mc)
    by_cases ne : b = c
    · subst c;simp only [ip,I,Bool.and_self,ne_eq,not_true_eq_false,decide_false,Bool.toNat_false]
      rw [G.sumNbr x (G.adj b)]
      exact flat.1 _ _ (G.memFamily.mp u).1.symm
    have e := G.overlapOdd flat u v ne (meetA b (sub mb) c (sub mc))
    simp only [ip,I,ne,ne_eq,not_false_eq_true,decide_true,Bool.toNat_true]
    refine Eq.trans ?_ e
    unfold common;congr 1;apply totalEq;intro i _
    rw [G.sym b i,G.sym c i]
  obtain ⟨a,ma⟩ := List.exists_mem_of_ne_nil I (List.length_pos_iff.mp pos)
  let U := fun b => plus (G.adj b) (mix G.adj T)
  let D := fun b j => U b j ^^ U b a
  have le : T.length ≤ (I.filter (· != a)).length := by
    apply dualBound _ _ nd D G.adj
    intro b mb c mc
    have z : ip I (fun _ => U b a) (G.adj c) = 0 := by
      cases U b a with
      | false => simp [ip,constantSum]
      | true =>
        simp only [ip,Bool.true_and,I]
        rw [G.sumNbr x (G.adj c)]
        exact flat.1 _ _ (G.memFamily.mp (subA (sub mc))).1.symm
    have t : ip I (mix G.adj T) (G.adj c) = 1 := by
      rw [mixIP,splitPoint _ c nd mc,gram c mc c mc]
      rw [totalEq (L := T.filter (· != c)) (g := fun _ => 1) (by
        intro j mj
        obtain ⟨m,n⟩ := List.mem_filter.mp mj
        have ne : j ≠ c := by simpa using n
        simp [gram j m c mc,ne]),constantSum]
      have := removeLength _ c nd mc
      have := G.degreeFour flat conn odd x
      simp;omega
    have e : ip I (D b) (G.adj c) = ip (I.filter (· != a)) (D b) (G.adj c) := by
      unfold ip
      rw [splitPoint _ a (G.nbrUnique x) ma]
      simp [D,I]
    rw [← e]
    unfold D
    rw [ipAdd,z]
    unfold U plus
    rw [ipAdd,t,gram b mb c mc]
    by_cases eq : b = c <;> simp [eq]
  have l := removeLength I a (G.nbrUnique x) ma
  change T.length = I.length at size
  omega

theorem colorCap (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a : α} (ha : G.adj x a) (sz : (G.block x a).length = 7)
    {D : List Nat} (inc : ∀ b ∈ G.family x, 0 < G.hits (G.block x a) b →
      pack G.adj b (G.block x a) ∈ palette D)
    {i : Nat} {s : Bool} (ok : SevenColor.meet ((palette D).filter (group i s))) :
    total (G.family x) (fun b => (group i s (pack G.adj b (G.block x a))).toNat) < G.deg x := by
  let R := G.block x a
  let q := fun b => pack G.adj b R
  let A := (G.family x).filter (fun b => group i s (q b))
  rw [← filterSum]
  apply G.cliqueCap flat conn odd (List.length_pos_of_mem (G.memNbr.mpr ha)) A
    List.filter_sublist.subset ((G.familyND x).sublist List.filter_sublist)
  have inside (b) (mb : b ∈ A) : q b ∈ (palette D).filter (group i s) := by
    obtain ⟨m,h⟩ := List.mem_filter.mp mb
    refine List.mem_filter.mpr ⟨inc b m ?_,h⟩
    simp [q,R,group,G.packHits sz] at h;omega
  intro b mb c mc
  rw [SevenColor.meet,List.all_eq_true] at ok
  have t := List.all_eq_true.mp (ok _ (inside b mb)) _ (inside c mc)
  have h : q b < 128 := by unfold q R;have := packBound G.adj b (G.block x a);rw [sz] at this;exact this
  have p : 0 < Fast.both (q b) (q c) := by
    apply Nat.pos_of_ne_zero;intro e
    have := (fastZero ⟨_,Nat.lt_of_le_of_lt Nat.and_le_left h⟩).mp e
    dsimp only at this;simp [this] at t
  unfold q R at p; rw [G.packCommon sz] at p
  obtain ⟨y,my,u⟩ := (positiveBit _ (fun y => G.adj y b && G.adj y c)).mp p
  exact (positiveBit _ (fun y => G.adj y b && G.adj y c)).mpr ⟨y,(List.mem_filter.mp my).1,u⟩

theorem colorBound (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a : α} (ha : G.adj x a) (act : 0 < G.codeg x a) (sz : (G.block x a).length = 7) :
    3 * G.deg x ≤ (G.selected x (G.block x a)).length + 17 := by
  rw [← G.hitsNbr] at act
  obtain ⟨j,mj,ja⟩ := G.hitsPos.mp act
  have xj := G.memNbr.mp mj
  obtain ⟨D,g,eq⟩ := G.colorExists flat ha xj ja sz
  unfold SevenColor.good at g
  dsimp only at g
  obtain ⟨i,_,u⟩ := List.any_eq_true.mp g
  have inc := fun b mb => G.paletteMem flat ha xj ja sz eq (b := b) mb

  simp only [Bool.and_eq_true] at u
  have t := G.colorCap flat conn odd ha sz inc u.1
  have f := G.colorCap flat conn odd ha sz inc u.2

  let R := G.block x a
  let B := G.block x j
  let S := G.selected x R
  let F := G.family x
  let q := fun b => pack G.adj b R
  have count (L : List α) : total F (fun b => (decide (b ∈ L)).toNat) ≤ L.length := by
    rw [← filterSum]
    apply sizeMono _ _ ((G.familyND x).sublist List.filter_sublist)
    intro b mb;exact of_decide_eq_true (List.mem_filter.mp mb).2
  have sum : total F (G.hits R) ≤
      total F (fun b => (decide (b ∈ S)).toNat) +
      2 * total F (fun b => (decide (b ∈ B)).toNat) +
      2 * total F (fun b => (group i true (q b)).toNat) +
      2 * total F (fun b => (group i false (q b)).toNat) := by
    rw [← timesSum,← timesSum,← timesSum,← total_add,← total_add,← total_add]
    apply sumLe;intro b mb
    by_cases h : 0 < G.hits R b
    · have l := G.hitLe R b
      have pk : Fast.fast (q b) = G.hits R b := G.packHits sz b
      have len : R.length = 7 := sz
      have budget : (G.hits R b % 2 = 0 ∧ b ∈ B) ∨
          (G.hits R b % 2 = 1 ∧ b ∈ S ∧ G.hits R b < 7) := by
        by_cases xb : G.adj x b
        · exact .inl ⟨G.blockZero flat ha b (G.memNbr.mpr xb),G.oppositeMem flat ha xj ja xb h⟩
        have m := G.memFamily.mp mb
        have eb : G.ext x b := ⟨m.1,Bool.eq_false_iff.mpr xb,m.2⟩
        have on : mix G.adj R b = true := by
          cases e : mix G.adj R b with
          | true => rfl
          | false => exact False.elim <| Nat.ne_of_gt h ((G.missBit flat ha eb).mpr e)
        exact .inr ⟨G.oddHit flat ha eb h,List.mem_filter.mpr ⟨G.memExt.mpr eb,on⟩,
          by rw [← sz];exact G.partialHit flat ha (by rw [G.hitsNbr] at act;exact act) eb⟩
      rcases budget with ⟨p,m⟩|⟨p,m,l⟩ <;>
        cases e : bit i (q b) <;> by_cases k : 5 ≤ G.hits R b <;> by_cases d : 3 ≤ G.hits R b <;> simp [group,pk,e,m,k,d] <;> omega
    · omega
  have mass : total F (G.hits R) = R.length * (G.deg x - 1) := by
    unfold hits
    rw [swapTotal F R (fun b y => (G.adj y b).toNat),← constantSum]
    apply totalEq;intro y my
    have e := G.familyRow (G.memNbr.mp (List.mem_filter.mp my).1)
    rw [← G.regular flat conn x y] at e
    unfold wt at e;unfold F;omega
  have := count S
  have := count B
  have len : B.length = 7 := (G.oppositeSize flat ha (G.selfLink flat x a ha) xj ja).trans sz
  unfold q S F R at *
  rw [sz] at mass
  omega

#print axioms colorBound
end PC90318.Graph
