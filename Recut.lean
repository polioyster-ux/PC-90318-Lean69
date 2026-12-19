import Joint67
namespace PC90318.Graph
open Walsh
variable {α : Type} (G : Graph α) [DecidableEq α]

structure Cell (x w : α) (R C : List α) : Prop where
  no : G.adj x w = false
  rows : R ⊆ G.nbrs x
  cols : C ⊆ G.nbrs w
  rn : R.Nodup
  cn : C.Nodup
  rp : 0 < R.length
  cp : 0 < C.length
  closed : ∀ i ∈ G.nbrs x, ∀ j ∈ G.nbrs w, G.adj i j → (i ∈ R ↔ j ∈ C)
  joint : ∀ i ∈ R, ∀ j ∈ R, G.Bridge w i j
  dual : ∀ i ∈ C, ∀ j ∈ C, G.Bridge x i j

theorem makeCell (flat : G.Flat) {x w a b : α} (no : G.adj x w = false)
    (xa : G.adj x a) (wb : G.adj w b) (ab : G.adj a b) :
    ∃ R C, G.Cell x w R C ∧ a ∈ R ∧ b ∈ C := by
  classical
  have wx : G.adj w x = false := by rw [G.sym,no]
  let R := (G.nbrs x).filter (fun i => decide (G.Bridge w a i))
  let C := (G.nbrs w).filter (fun j => decide (G.Bridge x b j))
  have ma : a ∈ R := List.mem_filter.mpr ⟨G.memNbr.mpr xa,decide_eq_true ⟨b,wb,ab,ab⟩⟩
  have mb : b ∈ C := List.mem_filter.mpr ⟨G.memNbr.mpr wb,decide_eq_true ⟨a,xa,G.rev ab,G.rev ab⟩⟩
  refine ⟨R,C,⟨no,List.filter_sublist.subset,List.filter_sublist.subset,
    (G.nbrUnique x).sublist List.filter_sublist,(G.nbrUnique w).sublist List.filter_sublist,
    List.length_pos_of_mem ma,List.length_pos_of_mem mb,?_,?_,?_⟩,ma,mb⟩
  · intro i mi j mj ij
    have xi := G.memNbr.mp mi
    have wj := G.memNbr.mp mj
    simp only [R,C,List.mem_filter,mi,mj,true_and,decide_eq_true_eq]
    constructor
    · rintro ⟨k,wk,ak,ik⟩
      exact G.bridgeTrans flat wx wb wk wj ⟨a,xa,G.rev ab,G.rev ak⟩ ⟨i,xi,G.rev ik,G.rev ij⟩
    rintro ⟨k,xk,bk,jk⟩
    exact G.bridgeTrans flat no xa xk xi ⟨b,wb,ab,G.rev bk⟩ ⟨j,wj,G.rev jk,ij⟩
  · intro i mi j mj
    obtain ⟨m,h⟩ := List.mem_filter.mp mi
    obtain ⟨n,k⟩ := List.mem_filter.mp mj
    exact G.bridgeTrans flat no (G.memNbr.mp m) xa (G.memNbr.mp n)
      (G.bridgeFlip (of_decide_eq_true h)) (of_decide_eq_true k)
  · intro i mi j mj
    obtain ⟨m,h⟩ := List.mem_filter.mp mi
    obtain ⟨n,k⟩ := List.mem_filter.mp mj
    exact G.bridgeTrans flat wx (G.memNbr.mp m) wb (G.memNbr.mp n)
      (G.bridgeFlip (of_decide_eq_true h)) (of_decide_eq_true k)

variable {G} {x w : α} {R C : List α}
set_option linter.unusedSectionVars false
namespace Cell
theorem flip (h : G.Cell x w R C) : G.Cell w x C R :=
  ⟨by rw [G.sym,h.no],h.cols,h.rows,h.cn,h.rn,h.cp,h.rp,
    fun j mj i mi e => (h.closed i mi j mj (G.rev e)).symm,h.dual,h.joint⟩

theorem row (h : G.Cell x w R C) {i : α} (m : i ∈ R) : G.adj x i := G.memNbr.mp (h.rows m)
theorem outside (h : G.Cell x w R C) {j : α} (m : j ∈ C) : j ≠ x := by
  intro e;subst j;have := h.flip.row m;rw [G.sym,h.no] at this;contradiction

theorem supp (h : G.Cell x w R C) {j : α} (m : j ∈ C) (f : Vec α) :
    total R (fun y => (G.adj y j && f y).toNat) =
    total (G.nbrs x) (fun y => (G.adj y j && f y).toNat) := by
  rw [Pivots.diffSum (G.nbrUnique x) h.rn h.rows]
  have zero : ∀ i ∈ (G.nbrs x).filter (fun i => decide (i ∉ R)), G.adj i j = false := by
    intro i mi;obtain ⟨n,t⟩ := List.mem_filter.mp mi
    exact Bool.eq_false_iff.mpr (fun k => (of_decide_eq_true t) ((h.closed i n j (h.cols m) k).mpr m))
  rw [totalEq (L := (G.nbrs x).filter (fun i => decide (i ∉ R))) (g := fun _ => 0) (by
    intro i mi;obtain ⟨n,t⟩ := List.mem_filter.mp mi
    have off : G.adj i j = false := Bool.eq_false_iff.mpr (fun k =>
      (of_decide_eq_true t) ((h.closed i n j (h.cols m) k).mpr m))
    simp [off]),constantSum,Nat.mul_zero,Nat.add_zero]


theorem hits (h : G.Cell x w R C) {j : α} (m : j ∈ C) :
    G.hits R j = G.codeg x j := by
  rw [← G.hitsNbr];simpa [Graph.hits] using h.supp m (fun _ => true)

theorem mem (h : G.Cell x w R C) {j : α} (m : j ∈ C) : j ∈ G.family x := by
  obtain ⟨i,xi,ji,_⟩ := h.dual j m j m
  exact G.inFamily (h.outside m) xi ji

theorem even (h : G.Cell x w R C) (flat : G.Flat) {j : α} (m : j ∈ C) :
    G.hits R j % 2 = 0 := by rw [h.hits m];exact flat.1 _ _ (h.outside m).symm

theorem gram (h : G.Cell x w R C) (flat : G.Flat) (b) (mb : b ∈ C) (c) (mc : c ∈ C) :
    G.common R b c % 2 = (decide (b ≠ c)).toNat := by
  by_cases e : b = c
  · subst c;simpa [common,Graph.hits] using h.even flat mb
  have eq : G.common R b c = G.common (G.nbrs x) b c := h.supp mb (fun y => G.adj y c)
  obtain ⟨i,xi,bi,ci⟩ := h.dual b mb c mc
  have t := G.overlapOdd flat (h.mem mb) (h.mem mc) e
    ((positiveBit _ (fun y => G.adj y b && G.adj y c)).mpr
      ⟨i,G.memNbr.mpr xi,by simp [G.rev bi,G.rev ci]⟩)
  simp [eq,e,t]

theorem dot (h : G.Cell x w R C) (flat : G.Flat) (b) (mb : b ∈ C) (c) (mc : c ∈ C) :
    ip R (G.adj b) (G.adj c) = (decide (b ≠ c)).toNat := by
  rw [← h.gram flat b mb c mc];unfold ip common;congr 1
  apply totalEq;intro i _;rw [G.sym b i,G.sym c i]

theorem odd (h : G.Cell x w R C) (flat : G.Flat) : R.length % 2 = 1 := by
  obtain ⟨a,ma⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp h.rp)
  exact oddRows R C G.adj a ma h.rn (fun _ m => h.even flat m) (h.flip.dot flat a ma)

theorem le (h : G.Cell x w R C) (flat : G.Flat) : C.length ≤ R.length := by
  obtain ⟨j,mj⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp h.cp)
  have bound : (C.filter (· != j)).length ≤ R.length := by
    apply dualBound _ _ (h.cn.sublist List.filter_sublist)
      (fun i y => G.adj i y ^^ G.adj j y) G.adj
    intro i mi k mk
    obtain ⟨m,n⟩ := List.mem_filter.mp mk
    simp at n
    rw [ipAdd,h.dot flat i (List.mem_filter.mp mi).1 k m,h.dot flat j mj k m]
    by_cases q : i = k <;> simp [Ne.symm n,q]
  have := removeLength C j h.cn mj
  have := h.odd flat
  have := h.flip.odd flat
  omega

theorem square (h : G.Cell x w R C) (flat : G.Flat) : C.length = R.length :=
  Nat.le_antisymm (h.le flat) (h.flip.le flat)

theorem large (h : G.Cell x w R C) (flat : G.Flat) : 3 ≤ R.length := by
  obtain ⟨j,m⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp h.cp)
  have t := (G.memFamily.mp (h.mem m)).2
  rw [← h.hits m] at t
  have := G.hitLe R j
  have := h.even flat m
  have := h.odd flat
  omega

theorem has (h : G.Cell x w R C) {b : α} (wb : G.adj w b) (t : 0 < G.hits R b) : b ∈ C := by
  obtain ⟨i,m,e⟩ := G.hitsPos.mp t
  exact (h.closed i (h.rows m) b (G.memNbr.mpr wb) e).mp m

theorem proper (h : G.Cell x w R C) (flat : G.Flat) {b : α} (mb : b ∈ G.family x) :
    G.hits R b < R.length := by
  have le := G.hitLe R b
  apply Nat.lt_of_le_of_ne le;intro e
  obtain ⟨j,m⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp h.cp)
  by_cases eq : j = b
  · subst j;have := h.even flat m;have := h.odd flat;omega
  have u := G.overlapOdd flat (h.mem m) mb eq
  have t : G.common (G.nbrs x) j b = G.hits R j := by
    unfold common;rw [← h.supp m (G.adj · b)]
    apply totalEq;intro i mi;simp [G.fullHits e i mi]
  rw [t,h.hits m] at u
  have := u (G.memFamily.mp (h.mem m)).2
  have := flat.1 _ _ (h.outside m).symm;omega


theorem linkTest (h : G.Cell x w R C) (flat : G.Flat) {v y : α}
    (mv : v ∈ R) (my : y ∈ G.nbrs x) :
    G.test x y w v = (decide (y ∈ R)).toNat := by
  have vw : v ≠ w := by intro e;subst v;have := h.row mv;rw [h.no] at this;contradiction
  simp only [test,vw,h.no,decide_false,Bool.toNat_false,Nat.add_zero,Nat.one_mul,G.tripleIP]
  by_cases m : y ∈ R
  · have t := h.flip.gram flat y m v mv
    unfold common at t
    rw [h.flip.supp m (G.adj · v)] at t
    have eq := totalEq (L := G.nbrs w)
      (f := fun j => (G.adj j y && G.adj j v).toNat)
      (g := fun j => (G.adj y j && G.adj v j).toNat)
      (by intro j _;dsimp;rw [G.sym j y,G.sym j v])
    rw [eq] at t
    by_cases q : y = v
    · subst y;simp [mv] at t ⊢;omega
    simp [q,m,Ne.symm q] at t ⊢;omega
  · have z : total (G.nbrs w) (fun j => (G.adj y j && G.adj v j).toNat) = 0 := by
      rw [totalEq (g := fun _ => 0) (by
        intro j mj
        by_cases e : G.adj v j
        · have k := (h.closed v (h.rows mv) j mj e).mp mv
          have off := Bool.eq_false_iff.mpr (fun f => m ((h.closed y my j mj f).mpr k))
          simp [off]
        simp [e]),constantSum,Nat.mul_zero]
    have ne : v ≠ y := by intro e;subst y;contradiction
    simp [m,z,ne]

theorem oddHit (h : G.Cell x w R C) (flat : G.Flat) {b : α} (mb : b ∈ G.family x)
    (out : b ∉ C) (hit : 0 < G.hits R b) : G.hits R b % 2 = 1 := by
  obtain ⟨v,mv,vb⟩ := G.hitsPos.mp hit
  let T := (G.nbrs x).filter (fun y => G.adj y b)
  have mr : v ∈ T := List.mem_filter.mpr ⟨h.rows mv,vb⟩
  have nd : T.Nodup := (G.nbrUnique x).sublist List.filter_sublist
  have par : ∀ j ∈ G.nbrs w, G.adj v j → G.hits T j % 2 = 1 := by
    intro j mj vj
    have mc := (h.closed v (h.rows mv) j mj vj).mp mv
    have bj : b ≠ j := by intro e;subst j;contradiction
    unfold Graph.hits T
    rw [crossFilter _ (fun y => G.adj y b) (fun y => G.adj y j)]
    exact G.overlapOdd flat mb (h.mem mc) bj
      ((positiveBit _ (fun y => G.adj y b && G.adj y j)).mpr ⟨v,h.rows mv,by simp [vb,vj]⟩)
  have e := G.sumTest h.no (h.row mv) T nd par
  have eq : total T (fun y => G.test x y w v) = G.hits R b := by
    rw [totalEq (g := fun y => (decide (y ∈ R)).toNat) (by
      intro y my;exact h.linkTest flat mv (List.mem_filter.mp my).1)]
    unfold T Graph.hits
    rw [crossFilter _ _ (fun y => decide (y ∈ R))]
    rw [Pivots.diffSum (G.nbrUnique x) h.rn h.rows]
    rw [totalEq (L := (G.nbrs x).filter (fun i => decide (i ∉ R))) (g := fun _ => 0)
      (by intro i mi;simp [of_decide_eq_true (List.mem_filter.mp mi).2]),constantSum,Nat.mul_zero,Nat.add_zero]
    apply totalEq;intro i mi;simp [mi]
  have ne : w ≠ v := by intro q;subst v;have := h.row mv;rw [h.no] at this;contradiction
  have hp := flat.1 _ _ ne
  rw [eq] at e
  simp [mr] at e
  omega
end Cell
end PC90318.Graph

