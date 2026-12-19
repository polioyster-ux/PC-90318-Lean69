import Obstruction
namespace PC90318.Graph
open Walsh
variable {α : Type} (G : Graph α) [DecidableEq α]

theorem turnAdj (flat : G.Flat) {x i j : α} (e : G.Thin x i) (xj : G.adj x j) :
    G.adj i (G.turn x i j) := by
  by_cases ij : i = j
  · subst j;rw [G.turnSelf];exact G.rev e.1
  exact (G.corner flat e xj ij).2.1

theorem transferBit (flat : G.Flat) {x i b c j : α} (e : G.Thin x i)
    (ib : G.adj i b = false) (xc : G.adj x c = false) (bc : G.adj b c)
    (xj : G.adj x j) (bj : G.adj b j) (cj : G.adj c (G.turn x i j))
    {v : α} (xv : G.adj x v) (bv : G.adj b v) :
    G.adj c (G.turn x i v) := by
  have bit (z) (xz : G.adj x z) (bz : G.adj b z) :
      G.test x i c z = (G.adj c (G.turn x i z)).toNat := by
    have iz : i ≠ z := by intro h;subst z;rw [G.rev bz] at ib;contradiction
    have zc : z ≠ c := by intro h;subst z;rw [xz] at xc;contradiction
    obtain ⟨ne,u,t⟩ := G.corner flat e xz iz
    exact G.stepBit e xz iz u t ne zc
  have h := flat.2 x i b c v j e.1 bc xv bv xj bj
  rw [bit v xv bv,bit j xj bj,cj] at h
  simpa using h

def Carries (x i b c : α) : Prop :=
  ∀ j, G.adj x j → G.adj b j = G.adj c (G.turn x i j)

theorem carriesFlip (flat : G.Flat) {x i b c : α} (e : G.Thin x i)
    (h : G.Carries x i b c) : G.Carries i x c b := by
  intro k ik
  rw [h _ (G.turnAdj flat (G.reverseThin flat e) ik),
    G.moveBack flat (G.reverseThin flat e) ik]

theorem transferFamily (flat : G.Flat) {x i b : α} (e : G.Thin x i)
    (mb : b ∈ G.family x) : ∃ c ∈ G.family i, G.Carries x i b c := by
  have r := G.reverseThin flat e
  have bx := (G.memFamily.mp mb).1
  cases ib : G.adj i b with
  | true =>
    obtain ⟨j,ji,xj,bj⟩ := G.another flat bx.symm e.1 (G.rev ib)
    refine ⟨j,G.inFamily ji r.1 (G.rev xj),?_⟩
    intro v xv
    by_cases iv : i = v
    · subst v;rw [G.turnSelf,G.rev ib,G.rev xj]
    obtain ⟨ne,iw,vw⟩ := G.corner flat e xv iv
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro bv
      have eq := (G.uniqueOther (r.2 b ib bx.symm) e.1 (G.rev ib) xj bj ji xv bv).resolve_left (Ne.symm iv)
      rw [← eq];exact vw
    · intro jw
      have eq := G.cornerEq flat e xj ji.symm iw jw ne
      rw [G.cornerEq flat e xj ji.symm ib (G.rev bj) bx] at eq
      rw [eq];exact G.rev vw
  | false =>
    obtain ⟨j,_,hj⟩ := (positiveBit G.V (fun z => G.adj x z && G.adj b z)).mp
      (G.memFamily.mp mb).2
    obtain ⟨xj,bj⟩ := (Bool.and_eq_true _ _).mp hj
    have ij : i ≠ j := by intro h;subst j;rw [G.rev bj] at ib;contradiction
    obtain ⟨ne,ik,jk⟩ := G.corner flat e xj ij
    have kb : G.turn x i j ≠ b := by intro h;rw [h,ib] at ik;contradiction
    obtain ⟨c,cj,kc,bc⟩ := G.another flat kb (G.rev jk) bj
    have ci : c ≠ i := by intro h;subst c;rw [G.rev bc] at ib;contradiction
    have xc : G.adj x c = false := by
      apply Bool.eq_false_iff.mpr;intro t
      exact (G.uniqueOther (r.2 _ ik ne.symm) e.1 (G.rev ik) xj (G.rev jk)
        ij.symm t kc).elim ci cj
    refine ⟨c,G.inFamily ci ik (G.rev kc),?_⟩
    intro v xv
    apply Bool.eq_iff_iff.mpr
    constructor
    · exact G.transferBit flat e ib xc bc xj bj (G.rev kc) xv
    · have h := G.transferBit flat r xc ib (G.rev bc) ik (G.rev kc)
        (by rw [G.moveBack flat e xj];exact bj) (G.turnAdj flat e xv)
      rwa [G.moveBack flat e xv] at h

#print axioms transferFamily

theorem matchTotal {A B : List α} (na : A.Nodup) (nb : B.Nodup)
    (R : α → α → Prop) (f g : α → Nat)
    (forward : ∀ a ∈ A, ∃ b ∈ B, R a b ∧ ∀ z ∈ B, R a z → z = b)
    (back : ∀ b ∈ B, ∃ a ∈ A, R a b ∧ ∀ z ∈ A, R z b → z = a)
    (same : ∀ a ∈ A, ∀ b ∈ B, R a b → f a = g b) : total A f = total B g := by
  classical
  let w := fun a b => if R a b then f a else 0
  have one (L : List α) (nd : L.Nodup) (h : α → Nat) (i) (mi : i ∈ L)
      (z : ∀ j ∈ L, j ≠ i → h j = 0) : total L h = h i := by
    rw [splitPoint _ i nd mi]
    have eq : total (L.filter (· != i)) h = total (L.filter (· != i)) (fun _ => 0) := by
      apply totalEq;intro j mj
      obtain ⟨m,n⟩ := List.mem_filter.mp mj
      exact z j m (by simpa using n)
    simp [eq,constantSum]
  refine Eq.trans ?_ ((swapTotal A B w).trans ?_)
  · apply totalEq;intro a ma
    obtain ⟨b,mb,r,u⟩ := forward a ma
    rw [one B nb (w a) b mb (by
      intro j mj ne;exact if_neg (fun t => ne (u j mj t)))]
    exact (if_pos r).symm
  · apply totalEq;intro b mb
    obtain ⟨a,ma,r,u⟩ := back b mb
    rw [one A na (fun z => w z b) a ma (by
      intro j mj ne;exact if_neg (fun t => ne (u j mj t)))]
    simpa [w,r] using same a ma b mb r

theorem turnTotal (flat : G.Flat) {x i : α} (e : G.Thin x i) (f g : α → Nat)
    (same : ∀ j, G.adj x j → f j = g (G.turn x i j)) :
    total (G.nbrs x) f = total (G.nbrs i) g := by
  refine matchTotal (G.nbrUnique x) (G.nbrUnique i) (fun j k => k = G.turn x i j) f g ?_ ?_ ?_
  · intro j m
    exact ⟨_,G.memNbr.mpr (G.turnAdj flat e (G.memNbr.mp m)),rfl,fun _ _ h => h⟩
  · intro k m
    have r := G.reverseThin flat e
    exact ⟨_,G.memNbr.mpr (G.turnAdj flat r (G.memNbr.mp m)),
      (G.moveBack flat r (G.memNbr.mp m)).symm,by
        intro z mz h;rw [h,G.moveBack flat e (G.memNbr.mp mz)]⟩
  · intro j mj k _ h;rw [h];exact same j (G.memNbr.mp mj)

theorem familyExt (flat : G.Flat) {x b c : α} (mb : b ∈ G.family x) (mc : c ∈ G.family x)
    (h : ∀ j, G.adj x j → G.adj b j = G.adj c j) : b = c := by
  apply Classical.byContradiction;intro ne
  have eq : G.common (G.nbrs x) b c = G.codeg x b := by
    rw [← G.hitsNbr,G.hitRow];apply totalEq;intro j mj
    rw [G.sym j b,G.sym j c,← h j (G.memNbr.mp mj),Bool.and_self]
  have o := G.overlapOdd flat mb mc ne (by rw [eq];exact (G.memFamily.mp mb).2)
  rw [eq,flat.1 x b (G.memFamily.mp mb).1.symm] at o;contradiction

theorem turnCodeg (flat : G.Flat) {x i j k : α} (e : G.Thin x i)
    (xj : G.adj x j) (xk : G.adj x k) :
    G.codeg j k = G.codeg (G.turn x i j) (G.turn x i k) := by
  have ij := G.turnAdj flat e xj
  have ik := G.turnAdj flat e xk
  unfold codeg
  rw [G.familySplit xj (G.adj k),G.familySplit ij (G.adj (G.turn x i k)),G.rev xk,G.rev ik]
  congr 1
  refine matchTotal (G.familyND x) (G.familyND i) (G.Carries x i) _ _ ?_ ?_ ?_
  · intro b mb
    obtain ⟨c,mc,h⟩ := G.transferFamily flat e mb
    refine ⟨c,mc,h,?_⟩
    intro z mz t
    apply G.familyExt flat mz mc;intro l il
    rw [G.carriesFlip flat e t l il,G.carriesFlip flat e h l il]
  · intro c mc
    have r := G.reverseThin flat e
    obtain ⟨b,mb,h⟩ := G.transferFamily flat r mc
    have u := G.carriesFlip flat r h
    refine ⟨b,mb,u,?_⟩
    intro z mz t
    apply G.familyExt flat mz mb;intro l xl
    rw [t l xl,u l xl]
  · intro b _ c _ t
    rw [G.sym j b,G.sym k b,t j xj,t k xk,G.sym c _,G.sym c _]

#print axioms turnCodeg

def score (x j : α) := total (G.nbrs x) (G.codeg j)
def incidences (s : Nat) (x : α) :=
  total (G.nbrs x) (fun j => (decide (G.score x j = s)).toNat)

omit [DecidableEq α] in
theorem scoreSym (x j : α) : G.score x j = G.score j x := by
  have rect (a b) : G.score a b =
      total (G.nbrs a) (fun k => total (G.nbrs b) (fun l => (G.adj k l).toNat)) := by
    apply totalEq;intro k _;rw [← G.hitsNbr,G.hitRow]
  rw [rect x j,rect j x,swapTotal (G.nbrs x) (G.nbrs j) (fun k l => (G.adj k l).toNat)]
  apply totalEq;intro l _;apply totalEq;intro k _;rw [G.sym k l]

theorem turnIncidences (flat : G.Flat) {x i : α} (e : G.Thin x i) (s : Nat) :
    G.incidences s x = G.incidences s i := by
  apply G.turnTotal flat e;intro j xj
  have h : G.score x j = G.score i (G.turn x i j) :=
    G.turnTotal flat e _ _ (fun _ xk => G.turnCodeg flat e xj xk)
  rw [h]

omit [DecidableEq α] in
theorem incidencesEven (s : Nat) : total G.V (G.incidences s) % 2 = 0 := by
  let w := fun x j => (G.adj x j && decide (G.score x j = s)).toNat
  have h : total G.V (G.incidences s) = total G.V (fun x => total G.V (w x)) := by
    apply totalEq;intro x _
    exact G.sumNbr x (fun j => decide (G.score x j = s))
  rw [h]
  apply evenMatrix
  · intro x j;unfold w;rw [G.sym x j,G.scoreSym x j]
  · intro x;simp [w,G.loopless]

theorem evenWitness (flat : G.Flat) (odd : G.V.length % 2 = 1) (s : Nat) :
    ∃ x, (∀ i, ¬ G.Thin x i) ∧ G.incidences s x % 2 = 0 := by
  apply Classical.byContradiction;intro no
  have h := G.thinParity flat (fun x => G.incidences s x + 1)
    (fun _ _ e => by dsimp;rw [G.turnIncidences flat e]) (by
      intro x hx;dsimp
      have n : G.incidences s x % 2 ≠ 0 := fun t => no ⟨x,hx,t⟩
      omega)
  rw [total_add,constantSum,Nat.mul_one] at h
  have := G.incidencesEven s
  omega

theorem residualTwelve (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (order : 3 < G.V.length) (small : G.V.length ≤ 61) :
    ∃ x, G.deg x = 12 ∧ (∀ i, ¬ G.Thin x i) ∧ G.incidences 42 x % 2 = 0 := by
  obtain ⟨x,h,t⟩ := G.evenWitness flat odd 42
  exact ⟨x,G.onlyTwelve flat conn odd order small x,h,t⟩

#print axioms evenWitness
#print axioms residualTwelve
#check residualTwelve
end PC90318.Graph

