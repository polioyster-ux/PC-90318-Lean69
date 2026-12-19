import Six

namespace PC90318.Graph
open Walsh
variable {α : Type} (G : Graph α) [DecidableEq α]

omit [DecidableEq α] in
theorem rev {x y : α} (e : G.adj x y) : G.adj y x := by rw [G.sym];exact e

omit [DecidableEq α] in
theorem memSupp {x y z : α} : z ∈ G.supp x y ↔ G.adj x z ∧ G.adj y z := by
  simp [supp,G.memNbr]

theorem another (flat : G.Flat) {x y z : α} (ne : x ≠ y) (xz : G.adj x z)
    (yz : G.adj y z) : ∃ w, w ≠ z ∧ G.adj x w ∧ G.adj y w := by
  have nd : (G.supp x y).Nodup := (G.nbrUnique x).sublist List.filter_sublist
  have l := removeLength _ z nd (G.memSupp.mpr ⟨xz,yz⟩)
  have e := flat.1 x y ne
  rw [← G.suppLength] at e
  obtain ⟨w,m⟩ := List.exists_mem_of_ne_nil ((G.supp x y).filter (· != z))
    (List.length_pos_iff.mp (by omega))
  obtain ⟨mw,h⟩ := List.mem_filter.mp m
  exact ⟨w,by simpa using h,G.memSupp.mp mw⟩

theorem uniqueOther {x y z w : α} (two : G.codeg x y = 2)
    (xz : G.adj x z) (yz : G.adj y z) (xw : G.adj x w) (yw : G.adj y w) (ne : w ≠ z)
    {t : α} (xt : G.adj x t) (yt : G.adj y t) : t = z ∨ t = w := by
  have nd : (G.supp x y).Nodup := (G.nbrUnique x).sublist List.filter_sublist
  have m := G.memSupp.mpr ⟨xz,yz⟩
  have l := removeLength _ z nd m
  rw [G.suppLength,two] at l
  obtain ⟨v,h⟩ := List.length_eq_one_iff.mp
    (show ((G.supp x y).filter (· != z)).length = 1 by omega)
  have eq {a} (xa : G.adj x a) (ya : G.adj y a) (az : a ≠ z) : a = v := by
    have ma : a ∈ (G.supp x y).filter (· != z) :=
      List.mem_filter.mpr ⟨G.memSupp.mpr ⟨xa,ya⟩,by simp [az]⟩
    simpa [h] using ma
  by_cases tz : t = z
  · exact .inl tz
  exact .inr ((eq xt yt tz).trans (eq xw yw ne).symm)

omit [DecidableEq α] in
theorem atMostTwo {x y z w : α}
    (h : ∀ t, G.adj x t → G.adj y t → t = z ∨ t = w) : G.codeg x y ≤ 2 := by
  rw [← G.suppLength]
  have nd : (G.supp x y).Nodup := (G.nbrUnique x).sublist List.filter_sublist
  apply sizeMono _ [z,w] nd
  intro t m
  obtain ⟨xt,yt⟩ := G.memSupp.mp m
  simpa using h t xt yt

theorem positiveEven (flat : G.Flat) {x y z : α} (ne : x ≠ y)
    (xz : G.adj x z) (yz : G.adj y z) : 2 ≤ G.codeg x y := by
  have e := flat.1 x y ne
  have p := List.length_pos_of_mem (G.memSupp.mpr ⟨xz,yz⟩)
  rw [G.suppLength] at p;omega

theorem noTwins (flat : G.Flat) {x y z : α} (ne : x ≠ y)
    (xz : G.adj x z) (yz : G.adj y z) (high : 3 ≤ G.deg z) :
    G.codeg x y < G.deg x := by
  rw [← G.suppLength]
  have le : (G.supp x y).length ≤ G.deg x := List.length_filter_le _ _
  apply Nat.lt_of_le_of_ne le
  intro eq
  have sub : ∀ i ∈ G.nbrs x, G.adj y i :=
    List.filter_eq_self.mp (List.Sublist.eq_of_length List.filter_sublist eq)
  have ex : ∃ v ∈ G.nbrs z, v ≠ x ∧ v ≠ y := by
    apply Classical.byContradiction;intro no
    have t := sizeMono _ [x,y] (G.nbrUnique z) (by
      intro i mi;by_cases a : i = x
      · simp [a]
      by_cases b : i = y
      · simp [b]
      exact False.elim (no ⟨i,mi,a,b⟩))
    simp at t;unfold deg at high;omega
  obtain ⟨v,mv,vx,vy⟩ := ex
  have odd := G.oddTriple flat z x y v (G.rev xz) (G.rev yz) (G.memNbr.mp mv) ne vx vy
  have e : G.triple v x y = G.codeg x v := by
    unfold triple codeg;apply totalEq;intro i _
    cases h : G.adj x i with
    | false => simp
    | true => simp [sub i (G.memNbr.mpr h)]
  rw [e,flat.1 _ _ vx.symm] at odd;contradiction

def Thin (x i : α) : Prop :=
  G.adj x i ∧ ∀ j, G.adj x j → i ≠ j → G.codeg i j = 2

theorem allThinFour (flat : G.Flat) (conn : G.Connected) {x i : α}
    (r : G.deg x = 4) (xi : G.adj x i) : G.Thin x i := by
  refine ⟨xi,?_⟩
  intro j xj ne
  have := G.positiveEven flat ne (G.rev xi) (G.rev xj)
  have := G.noTwins flat ne (G.rev xi) (G.rev xj) (by omega)
  have := flat.1 i j ne
  have := G.regular flat conn x i
  omega

#print axioms allThinFour


theorem triplePair {x i j w c : α} (two : G.codeg i j = 2)
    (xi : G.adj x i) (xj : G.adj x j) (iw : G.adj i w) (jw : G.adj j w)
    (ne : w ≠ x) :
    G.triple j i c = (G.adj c x).toNat + (G.adj c w).toNat := by
  have t : G.triple j i c = total (G.supp i j) (fun u => (G.adj c u).toNat) := by
    rw [supp,crossFilter _ _ (G.adj c),G.sumNbr i (fun u => G.adj j u && G.adj c u)]
    unfold triple;apply totalEq;intro u _
    rw [Bool.and_comm (G.adj j u) (G.adj i u),Bool.and_assoc]
  have nd : (G.supp i j).Nodup := (G.nbrUnique i).sublist List.filter_sublist
  have m := G.memSupp.mpr ⟨G.rev xi,G.rev xj⟩
  have mw : w ∈ (G.supp i j).filter (· != x) :=
    List.mem_filter.mpr ⟨G.memSupp.mpr ⟨iw,jw⟩,by simp [ne]⟩
  have l := removeLength _ x nd m
  rw [G.suppLength,two] at l
  obtain ⟨v,h⟩ := List.length_eq_one_iff.mp
    (show ((G.supp i j).filter (· != x)).length = 1 by omega)
  have e : w = v := by simpa [h] using mw
  rw [t,splitPoint _ x nd m,h,e];simp [total]

theorem reverseThin (flat : G.Flat) {x i : α} (thin : G.Thin x i) : G.Thin i x := by
  refine ⟨G.rev thin.1,?_⟩
  intro w iw xw
  obtain ⟨j,ji,xj,wj⟩ := G.another flat xw thin.1 (G.rev iw)
  refine Nat.le_antisymm (G.atMostTwo (z := i) (w := j) ?_)
    (G.positiveEven flat xw thin.1 (G.rev iw))
  intro t xt wt
  by_cases ti : t = i
  · exact .inl ti
  by_cases tj : t = j
  · exact .inr tj
  have h := G.oddTriple flat x i t j thin.1 xt xj (Ne.symm ti) ji (Ne.symm tj)
  rw [G.triplePair (thin.2 j xj ji.symm) thin.1 xj iw (G.rev wj) xw.symm,
      G.rev xt,G.rev wt] at h
  contradiction

theorem stepBit {x i j w c : α} (thin : G.Thin x i) (xj : G.adj x j)
    (ij : i ≠ j) (iw : G.adj i w) (jw : G.adj j w) (wx : w ≠ x) (jc : j ≠ c) :
    G.test x i c j = (G.adj c w).toNat := by
  unfold test
  rw [G.triplePair (thin.2 j xj ij) thin.1 xj iw jw wx,G.sym x c]
  simp only [ij.symm,jc,decide_false,Bool.toNat_false]
  cases G.adj c x <;> cases G.adj c w <;> rfl

theorem thinAcross (flat : G.Flat) {x i j k : α} (u : G.Thin x i) (v : G.Thin x j)
    (ij : i ≠ j) (ik : G.adj i k) (jk : G.adj j k) (kx : k ≠ x) :
    G.Thin i k := by

  suffices G.Thin k i from G.reverseThin flat this
  refine ⟨G.rev ik,?_⟩
  intro b kb ib
  by_cases eq : b = j
  · subst b;exact u.2 j v.1 ij
  have xb : G.adj x b = false := by
    cases t : G.adj x b with
    | false => rfl
    | true =>
      have h := G.uniqueOther ((G.reverseThin flat u).2 k ik kx.symm)
        u.1 (G.rev ik) v.1 (G.rev jk) ij.symm t kb
      exact False.elim (h.elim (Ne.symm ib) eq)
  obtain ⟨z,zk,jz,bz⟩ := G.another flat (Ne.symm eq) jk (G.rev kb)
  have zx : z ≠ x := by intro e;subst z;rw [G.rev bz] at xb;contradiction
  obtain ⟨l,lj,xl,zl⟩ := G.another flat zx.symm v.1 (G.rev jz)
  obtain ⟨w,wk,iw,bw⟩ := G.another flat ib ik (G.rev kb)
  have bridge (t) (it : G.adj i t) (bt : G.adj b t) (tk : t ≠ k) : G.adj t l := by
    have tx : t ≠ x := by intro e;subst t;rw [G.rev bt] at xb;contradiction
    obtain ⟨s,si,xs,ts⟩ := G.another flat tx.symm u.1 (G.rev it)
    have sj : s ≠ j := by
      intro e;subst s
      have h := G.uniqueOther (u.2 j v.1 ij) (G.rev u.1) (G.rev v.1) ik jk kx it (G.rev ts)
      exact h.elim tx tk
    have tz : t ≠ z := by
      intro e;subst t
      have h := G.uniqueOther (u.2 j v.1 ij) (G.rev u.1) (G.rev v.1) ik jk kx it jz
      exact h.elim zx zk
    have ri := G.reverseThin flat u
    have h := flat.2 i x b z k t ri.1 bz ik (G.rev kb) it bt
    rw [G.stepBit ri ik kx.symm v.1 (G.rev jk) ij.symm zk.symm,
      G.stepBit ri it tx.symm xs ts si tz,G.rev jz] at h
    have zs : G.adj z s := by simpa using h.symm
    have sl := G.uniqueOther ((G.reverseThin flat v).2 z jz zx.symm)
      v.1 (G.rev jz) xl zl lj xs zs
    rw [← sl.resolve_left sj];exact ts
  have wl := bridge w iw bw wk
  have il : i ≠ l := by
    intro e;subst l
    have h := G.uniqueOther (u.2 j v.1 ij) (G.rev u.1) (G.rev v.1) ik jk kx (G.rev zl) jz
    exact h.elim zx zk
  have wx : w ≠ x := by intro e;subst w;rw [G.rev bw] at xb;contradiction
  refine Nat.le_antisymm (G.atMostTwo (z := k) (w := w) ?_)
    (G.positiveEven flat ib ik (G.rev kb))
  intro t it bt
  by_cases tk : t = k
  · exact .inl tk
  have tl := bridge t it bt tk
  have tx : t ≠ x := by intro e;subst t;rw [G.rev bt] at xb;contradiction
  exact .inr ((G.uniqueOther (u.2 l xl il) (G.rev u.1) (G.rev xl)
    iw (G.rev wl) wx it (G.rev tl)).resolve_left tx)

#print axioms thinAcross


noncomputable def turn (x i j : α) : α := by
  classical
  exact if h : i ≠ j ∧ ∃ w, w ≠ x ∧ G.adj i w ∧ G.adj j w then
    Classical.choose h.2 else x

theorem turnSelf (x i : α) : G.turn x i i = x := by simp [turn]

theorem corner (flat : G.Flat) {x i j : α} (u : G.Thin x i) (xj : G.adj x j)
    (ij : i ≠ j) :
    G.turn x i j ≠ x ∧ G.adj i (G.turn x i j) ∧ G.adj j (G.turn x i j) := by
  have h := G.another flat ij (G.rev u.1) (G.rev xj)
  unfold turn
  rw [dif_pos ⟨ij,h⟩]
  exact Classical.choose_spec h

theorem cornerEq (flat : G.Flat) {x i j w : α} (u : G.Thin x i) (xj : G.adj x j)
    (ij : i ≠ j) (iw : G.adj i w) (jw : G.adj j w) (wx : w ≠ x) :
    G.turn x i j = w := by
  obtain ⟨ne,h,k⟩ := G.corner flat u xj ij
  exact (G.uniqueOther (u.2 j xj ij) (G.rev u.1) (G.rev xj) iw jw wx h k).resolve_left ne

theorem moveThin (flat : G.Flat) {x i j : α} (u : G.Thin x i) (v : G.Thin x j) :
    G.Thin i (G.turn x i j) := by
  by_cases eq : i = j
  · subst j;rw [G.turnSelf];exact G.reverseThin flat u
  obtain ⟨ne,h,k⟩ := G.corner flat u v.1 eq
  exact G.thinAcross flat u v eq h k ne

theorem moveBack (flat : G.Flat) {x i j : α} (u : G.Thin x i) (xj : G.adj x j) :
    G.turn i x (G.turn x i j) = j := by
  by_cases eq : i = j
  · subst j;rw [G.turnSelf,G.turnSelf]
  obtain ⟨ne,h,k⟩ := G.corner flat u xj eq
  exact G.cornerEq flat (G.reverseThin flat u) h ne.symm xj (G.rev k) (Ne.symm eq)

theorem turnSym (flat : G.Flat) {x i j : α} (u : G.Thin x i) (v : G.Thin x j) :
    G.turn x i j = G.turn x j i := by
  by_cases eq : i = j
  · subst j;rfl
  obtain ⟨ne,h,k⟩ := G.corner flat v u.1 (Ne.symm eq)
  exact G.cornerEq flat u v.1 eq k h ne

theorem squareMove (flat : G.Flat) {x i j l : α} (u : G.Thin x i) (v : G.Thin x j)
    (w : G.Thin x l) :
    G.turn i (G.turn x i j) (G.turn x i l) =
    G.turn j (G.turn x j i) (G.turn x j l) := by
  by_cases eq : i = j
  · subst j;rfl
  obtain ⟨kx,ik,jk⟩ := G.corner flat u v.1 eq
  have s := G.turnSym flat u v
  have ui := G.moveThin flat u v
  have vj := G.moveThin flat v u
  rw [← s] at vj ⊢
  let k := G.turn x i j
  by_cases li : l = i
  · subst l;rw [← s,G.turnSelf,G.turnSelf]
    exact G.cornerEq flat ui (G.rev u.1) kx (G.rev jk) v.1 (Ne.symm eq)
  by_cases lj : l = j
  · subst l;rw [G.turnSelf,G.turnSelf]
    exact (G.cornerEq flat vj (G.rev v.1) kx (G.rev ik) u.1 eq).symm
  obtain ⟨px,ip',lp⟩ := G.corner flat u w.1 (Ne.symm li)
  obtain ⟨qx,jq,lq⟩ := G.corner flat v w.1 (Ne.symm lj)
  have kp : k ≠ G.turn x i l := by
    intro e
    have t := G.moveBack flat u w.1
    rw [← e,G.moveBack flat u v.1] at t
    exact lj t.symm
  have kq : k ≠ G.turn x j l := by
    intro e
    have t := G.moveBack flat v w.1
    unfold k at e
    rw [← e,s,G.moveBack flat v u.1] at t
    exact li t.symm
  let c := G.turn i k (G.turn x i l)
  obtain ⟨ci,kc,pc⟩ := G.corner flat ui ip' kp
  have cj : c ≠ j := by
    intro e
    have pj : G.adj j (G.turn x i l) := by rw [← e];exact G.rev pc
    have p := G.uniqueOther (u.2 j v.1 eq) (G.rev u.1) (G.rev v.1) ik jk kx ip' pj
    exact kp (p.resolve_left px).symm
  have h := flat.2 x l k c i j w.1 kc u.1 (G.rev ik) v.1 (G.rev jk)
  rw [G.stepBit w u.1 li lp ip' px ci.symm,G.stepBit w v.1 lj lq jq qx cj.symm,
    G.rev pc] at h
  have cq : G.adj c (G.turn x j l) := by simpa using h.symm
  exact (G.cornerEq flat vj jq kq kc (G.rev cq) cj).symm

#print axioms squareMove



end PC90318.Graph
