import ProductBound
namespace PC90318.Graph
open Walsh Pivots
namespace Pivots
variable {α β : Type}

inductive Gen (B : List β) (F : β → Vec α) : Vec α → Prop
  | zero : Gen B F zeroV
  | row {i} : i ∈ B → Gen B F (F i)
  | add {f g} : Gen B F f → Gen B F g → Gen B F (plus f g)

def rows (B : List β) (F : β → Vec α) : Space α := ⟨Gen B F,.zero,fun h k => .add h k⟩

theorem onRows {B : List β} {F : β → Vec α} {I : List α} {v u : Vec α}
    (m : rows B F u) (h : ∀ i ∈ B, ip I (F i) v = 0) : ip I u v = 0 := by
  change Gen B F u at m
  induction m with
  | zero => simp [ip,zeroV,constantSum]
  | row a => exact h _ a
  | add _ _ p q => unfold plus;rw [ipAdd,p,q]

theorem rowProducts {B C : List β} {F H : β → Vec α} {T : Space α}
    (base : ∀ i ∈ B, ∀ j ∈ C, T (times (F i) (H j))) :
    ∀ f, rows B F f → ∀ g, rows C H g → T (times f g) := by
  intro f m g n
  change Gen B F f at m
  induction m with
  | zero => rw [show times zeroV g = zeroV by funext i;simp [times,zeroV]];exact T.zero
  | @row i mi =>
    change Gen C H g at n
    induction n with
    | zero => rw [show times (F i) zeroV = zeroV by funext j;simp [times,zeroV]];exact T.zero
    | row a => exact base i mi _ a
    | @add a b _ _ p q =>
      rw [show times (F i) (plus a b) = plus (times (F i) a) (times (F i) b) by
        funext j;unfold times plus;cases e : F i j <;> simp [e]]
      exact T.add p q
  | @add a b _ _ p q =>
    rw [show times (plus a b) g = plus (times a g) (times b g) by
      funext j;unfold times plus;cases e : g j <;> simp [e]]
    exact T.add p q

theorem flagRank {I K : List α} {B : List β} {U V : β → Vec α}
    {P : Space α} (flag : Tri I U V B) (inside : ∀ i ∈ B, P (U i))
    (ctrl : Controls P I K) : B.length ≤ K.length := by
  classical
  induction B generalizing U P K with
  | nil => simp
  | cons i B ih =>
    obtain ⟨d,o,t⟩ := flag
    have pi := inside i (by simp)
    have ex : ∃ k ∈ K, U i k := by
      apply Classical.byContradiction;intro no
      have off := ctrl _ pi (fun k m => Bool.eq_false_iff.mpr (fun e => no ⟨k,m,e⟩))
      unfold ip at d
      rw [totalEq (g := fun _ => 0) (by intro j m;simp [off j m]),constantSum] at d
      simp at d
    obtain ⟨k,m,w⟩ := ex
    let X := fun j => if U j k then plus (U i) (U j) else U j
    have r : Tri I X V B := by
      apply triCongr t;intro j _ l ml
      unfold X;split
      · unfold plus;rw [ipAdd,o l ml];unfold ip;omega
      rfl
    have inc (j) (mj : j ∈ B) : cut P [k] (X j) := by
      have a := inside j (List.mem_cons_of_mem _ mj)
      refine ⟨?_,?_⟩
      · unfold X;split
        · exact P.add pi a
        exact a
      cases z : U j k <;> simp [Off,X,z,w,plus]
    have cc : Controls (cut P [k]) I (K.erase k) := by
      intro g q u;apply ctrl g q.1
      intro v mv;by_cases eq : v = k
      · subst v;exact q.2 k (by simp)
      exact u v ((List.mem_erase_of_ne eq).mpr mv)
    have := ih r inc cc
    rw [List.length_erase_of_mem m] at this
    have := List.length_pos_of_mem m;simp;omega
end Pivots


variable {α : Type} (G : Graph α) [DecidableEq α]

def negRow (i : α) : Vec α := fun j => !G.adj i j

theorem sideRank (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b : α} (ha : G.adj x a) (hb : G.adj x b) (ab : G.block x a ≠ G.block x b) :
    (G.block x b).length ≤ dim (rows (G.block x b) G.negRow) (G.both x a b) + 1 := by
  let L := G.both x a b
  let B := G.block x b
  have nd : B.Nodup := (G.nbrUnique x).sublist List.filter_sublist
  have m : b ∈ B := G.selfLink flat x b hb
  let U := fun i => plus (G.negRow i) (G.negRow b)
  have f : Tri L U G.adj (B.erase b) := by
    have nd' := nd.erase b
    suffices ∀ S ⊆ B.erase b, S.Nodup → Tri L U G.adj S from this _ (List.Subset.refl _) nd'
    intro S
    induction S with
    | nil => exact fun _ _ => trivial
    | cons i S ih =>
      intro sub h
      have mi := List.erase_subset (sub List.mem_cons_self)
      have e (j) (mj : j ∈ B.erase b) : ip L (U i) (G.adj j) = (decide (i = j)).toNat := by
        have ne : b ≠ j := by intro eq;subst j;exact nd.not_mem_erase mj
        have id : U i = plus (G.adj i) (G.adj b) := by
          funext z;simp [U,negRow,plus]
        rw [id];unfold L plus
        rw [ipAdd,G.jointSame flat conn odd ha hb ab mi (List.erase_subset mj),
          G.jointSame flat conn odd ha hb ab m (List.erase_subset mj)]
        by_cases q : i = j <;> simp [q,ne]
      obtain ⟨n,d⟩ := List.nodup_cons.mp h
      refine ⟨by simpa using e i (sub List.mem_cons_self),?_,
        ih (fun _ z => sub (List.mem_cons_of_mem _ z)) d⟩
      intro j mj
      have ne : i ≠ j := fun t => n (t.symm ▸ mj)
      simp [e j (sub (List.mem_cons_of_mem _ mj)),ne]
  obtain ⟨K,k⟩ := basis (rows B G.negRow) L
  have le := flagRank f (fun i mi => show Gen B G.negRow (U i) from .add
    (.row (List.erase_subset mi)) (.row m)) k.ctrl
  rw [List.length_erase_of_mem m,← k.size] at le
  unfold B L at le;omega

theorem jointEven (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b y z : α} (ha : G.adj x a) (hb : G.adj x b)
    (ab : G.block x a ≠ G.block x b) (my : y ∈ G.block x b) (mz : z ∈ G.block x a) :
    ip (G.both x a b) (G.productRow y z) (fun _ => true) = 0 := by
  let L := G.both x a b
  have t := mixIP G.adj (G.block x b) L (G.productRow y z)
  rw [totalEq (g := fun _ => 0) (by
    intro k mk;rw [symIP];exact G.productOrth flat conn odd ha hb ab my mz mk),
    constantSum,Nat.mul_zero] at t
  rw [symIP];unfold ip at *
  refine Eq.trans ?_ t
  congr 1;apply totalEq;intro i mi
  rw [(List.mem_filter.mp mi).2]



def perpSpace (L : List α) (cond : Vec α → Prop) : Space α where
  mem t := ∀ w, cond w → ip L t w = 0
  zero := by intro w _; simp [ip,zeroV,constantSum]
  add := by
    intro u v a b w h;unfold plus;rw [ipAdd,a w h,b w h]

theorem jointLarge (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b : α} (ha : G.adj x a) (hb : G.adj x b) (ab : G.block x a ≠ G.block x b)
    (actA : 0 < G.codeg x a) (actB : 0 < G.codeg x b)
    (len : (G.block x a).length + (G.block x b).length = 14)
    (full : ∀ i ∈ G.both x a b, ∀ k ∈ G.nbrs x, G.adj k i →
      k ∈ G.block x a ∨ k ∈ G.block x b) :
    22 ≤ (G.both x a b).length := by
  let L := G.both x a b
  let A := G.block x a
  let B := G.block x b
  let P := rows B G.negRow
  let Q := rows A G.negRow
  obtain ⟨F,flag,h,ann⟩ := G.stacked flat conn odd ha hb ab
  let T := perpSpace L (fun w => w = (fun _ => true) ∨
    (∃ i ∈ B, w = G.adj i) ∨ (∃ i ∈ A, w = G.adj i) ∨ (∃ p ∈ F, w = p.2))
  have nd : L.Nodup :=
    ((G.unique.sublist List.filter_sublist).sublist List.filter_sublist).sublist List.filter_sublist
  have ex (i) (mi : i ∈ L) := G.memExt.mp (List.mem_filter.mp (List.mem_filter.mp mi).1).1
  have left (i) (mi : i ∈ L) : ∃ f, P f ∧ f i = true := by
    obtain ⟨y,my,o⟩ := G.absentLabel flat hb actB (ex i mi)
    exact ⟨G.negRow y,Gen.row my,by simp [negRow,o]⟩
  have right (i) (mi : i ∈ L) : ∃ f, Q f ∧ f i = true := by
    obtain ⟨z,mz,o⟩ := G.absentLabel flat ha actA (ex i mi)
    exact ⟨G.negRow z,Gen.row mz,by simp [negRow,o]⟩
  have data : Data L P Q T := by
    refine ⟨nd,left,right,?_,rowProducts ?_,?_,?_⟩
    · intro i mi j mj ne
      obtain ⟨k,mk,ki,kj⟩ := G.pureExclusive flat (ex i mi) (ex j mj) ne
      rcases full i mi k mk ki with u|u
      · obtain ⟨f,p,t⟩ := left j mj
        exact ⟨f,G.negRow k,p,Gen.row u,by simp [times,t,negRow,ki,kj]⟩
      obtain ⟨g,q,t⟩ := right j mj
      exact ⟨G.negRow k,g,Gen.row u,q,by simp [times,t,negRow,ki,kj]⟩
    · intro y my z mz w mw
      change ip L (G.productRow y z) w = 0
      rcases mw with rfl|⟨k,mk,rfl⟩|⟨k,mk,rfl⟩|⟨p,mp,rfl⟩
      · exact G.jointEven flat conn odd ha hb ab my mz
      · exact G.productOrth flat conn odd ha hb ab my mz mk
      · unfold L;rw [G.bothSwap,G.productSwap]
        exact G.productOrth flat conn odd hb ha ab.symm mz my mk
      exact ann y my z mz p mp
    · intro t mt
      simpa [ip,wt] using mt _ (.inl rfl)
    · intro t mt
      have ort (i) (h : i ∈ B ∨ i ∈ A) : ip L (G.negRow i) t = 0 := by
        have z : ip L t (G.adj i) = 0 := mt _ (h.elim
          (fun m => .inr (.inl ⟨i,m,rfl⟩)) (fun m => .inr (.inr (.inl ⟨i,m,rfl⟩))))
        have u : G.negRow i = fun j => true ^^ G.adj i j := by funext j;simp [negRow]
        rw [u,ipAdd,symIP,symIP L (G.adj i),z,mt _ (.inl rfl)]
      constructor
      · intro f p;rw [symIP];exact onRows p (fun i m => ort i (.inl m))
      · intro g q;rw [symIP];exact onRows q (fun i m => ort i (.inr m))
  have le := triBound nd flag
  have pos : 0 < L.length := by omega
  have lower := tensorStrict data pos
  obtain ⟨R,r,size,inc⟩ := flagSpace nd T
  have ub := triBound nd (triJoin r flag (by
    intro u mu v mv;exact inc u mu _ (.inr (.inr (.inr ⟨v,mv,rfl⟩)))))
  rw [List.length_append,size] at ub
  have p := G.sideRank flat conn odd ha hb ab
  have q := G.sideRank flat conn odd hb ha ab.symm
  rw [G.bothSwap] at q
  unfold P Q B A L at *;omega
#print axioms jointLarge


structure Pair67 (x a b : α) : Prop where
  degree : G.deg x = 16
  small : G.V.length ≤ 67
  ha : G.adj x a
  hb : G.adj x b
  actA : 0 < G.codeg x a
  actB : 0 < G.codeg x b
  ne : G.block x a ≠ G.block x b
  cover : G.Cover x (fun y => decide (0 < G.codeg x y)) [G.block x a,G.block x b]
theorem inactiveSizePair {x a b : α} (P : G.Pair67 x a b) :
    (G.inactive x).length + ((G.block x a).length + (G.block x b).length) = 16 := by
  have e := splitFilter (G.nbrs x) (fun _ => true) (fun i => decide (0 < G.codeg x i))
  rw [List.filter_eq_self.mpr (show ∀ i ∈ G.nbrs x, true = true by simp)] at e
  simp at e
  have h := P.cover.2.2
  simp at h
  have d := P.degree
  unfold deg at d
  unfold inactive;omega

theorem partitionBitPair {x a b : α} (P : G.Pair67 x a b) {y : α} (my : y ∈ G.nbrs x) :
    (decide (y ∈ G.block x a)).toNat + (decide (y ∈ G.block x b)).toNat +
      (decide (y ∈ G.inactive x)).toNat = 1 := by
  have h := P.cover.2.1 y my
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at h
  rw [h];by_cases c : 0 < G.codeg x y <;> simp [inactive,my,c]

theorem loadSumPair {x a b : α} (P : G.Pair67 x a b) (c : α) :
    G.hits (G.block x a) c + G.hits (G.block x b) c + G.hits (G.inactive x) c =
      G.codeg x c := by
  have e (q : α → Bool) := G.load (R := (G.nbrs x).filter q)
    ((G.nbrUnique x).sublist List.filter_sublist) List.filter_sublist.subset (G.nbrUnique x) c
  rw [← G.hitsNbr,block,block,inactive,e,e,e,← total_add,← total_add]
  apply totalEq;intro i mi
  cases h : G.adj i c with
  | false => simp
  | true => simp only [Bool.and_true,Bool.toNat_true];exact G.partitionBitPair P mi

theorem pureExistsPair (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b : α} (P : G.Pair67 x a b) :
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

theorem inactiveTotalPair {x a b : α} (P : G.Pair67 x a b)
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

theorem fourLoadsPair (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b : α} (P : G.Pair67 x a b) (two : (G.inactive x).length = 2) :
    (G.both x a b).length ≤ 21 ∧ ∀ c ∈ G.both x a b, G.hits (G.inactive x) c = 0 := by
  obtain ⟨c,mc,ac,bc⟩ := G.pureExistsPair flat conn odd P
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
    have := G.loadSumPair P d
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
  rw [total_add,total_add,← n,G.inactiveTotalPair P flat conn,constantSum,countOne (G.exterior x)
    (G.unique.sublist List.filter_sublist) c] at sum
  simp [mc,two] at sum
  have := G.distanceBound x
  have := P.degree
  have := P.small
  omega


theorem excludeFour67 (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (small : G.V.length ≤ 67) {x : α} (r : G.deg x = 16) {A B : List α}
    (cover : G.Cover x (fun y => decide (0 < G.codeg x y)) [A,B])
    (sum : A.length + B.length = 14) : False := by
  obtain ⟨a,ma,act,rfl⟩ := cover.1 A (by simp)
  obtain ⟨b,mb,actb,rfl⟩ := cover.1 B (by simp)
  have ha := G.memNbr.mp ma
  have hb := G.memNbr.mp mb
  have ne : G.block x a ≠ G.block x b := by simpa using G.activeDistinct flat cover
  have p : G.Pair67 x a b := ⟨r,small,ha,hb,act,actb,ne,cover⟩
  have sz := G.inactiveSizePair p
  obtain ⟨le,z⟩ := G.fourLoadsPair flat conn odd p (by omega)
  apply Nat.not_le_of_lt (show (G.both x a b).length < 22 by omega)
  apply G.jointLarge flat conn odd ha hb ne act actb sum
  intro i mi k mk ki
  by_cases m : k ∈ G.inactive x
  · have := G.hitsPos.mpr (show ∃ y ∈ G.inactive x, G.adj y i from ⟨k,m,ki⟩)
    have := z i mi;omega
  have h := G.partitionBitPair p mk
  by_cases a1 : k ∈ G.block x a
  · exact .inl a1
  simp [a1,m] at h;exact .inr h

#print axioms excludeFour67
end PC90318.Graph

