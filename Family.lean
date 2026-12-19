import Cube

namespace PC90318.Graph
open Walsh
variable {α : Type} (G : Graph α) [DecidableEq α]

def family (x : α) := G.V.filter (fun f => decide (f ≠ x ∧ 0 < G.codeg x f))

theorem memFamily {x f : α} : f ∈ G.family x ↔ f ≠ x ∧ 0 < G.codeg x f := by
  simp [family,G.complete]

theorem familyND (x : α) : (G.family x).Nodup := G.unique.sublist List.filter_sublist

theorem inFamily {x f i : α} (fx : f ≠ x) (xi : G.adj x i) (fi : G.adj f i) :
    f ∈ G.family x := by
  rw [G.memFamily,← G.suppLength]
  exact ⟨fx,List.length_pos_of_mem (G.memSupp.mpr ⟨xi,fi⟩)⟩

theorem familySplit {x i : α} (xi : G.adj x i) (v : Vec α) :
    total G.V (fun j => (G.adj i j && v j).toNat) =
    (v x).toNat + total (G.family x) (fun j => (G.adj i j && v j).toNat) := by
  rw [splitPoint _ x G.unique (G.complete x),G.rev xi,Bool.true_and,family,sumFiltered,sumFiltered]
  congr 1;apply totalEq;intro j _
  by_cases h : j = x
  · subst j;simp
  cases t : G.adj i j with
  | false => simp
  | true =>
    have p := (G.memFamily.mp (G.inFamily h xi (G.rev t))).2
    simp [h,p]

theorem familyRow {x i : α} (xi : G.adj x i) :
    G.deg i = 1 + wt (G.family x) (G.adj i) := by
  rw [G.degTotal]
  simpa [wt] using G.familySplit xi (fun _ => true)

theorem familyGram (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x i : α} (xi : G.adj x i) (w : α) :
    ip (G.family x) (G.adj i) (G.adj w) = (G.adj x w).toNat := by
  have t := G.rowsOrth flat conn odd i w
  unfold ip at *
  rw [G.familySplit xi,G.sym w x] at t
  cases e : G.adj x w <;> simp [e] at t ⊢ <;> omega

theorem familyDual (flat : G.Flat) {x a k i j : α}
    (xa : G.adj x a) (xk : G.adj x k) (xi : G.adj x i) (xj : G.adj x j)
    (ak : a ≠ k) (_ia : i ≠ a) (ik : i ≠ k) (ja : j ≠ a) (jk : j ≠ k) :
    ip (G.family x) (plus (G.adj i) (G.adj a)) (G.meet k j) = (decide (i = j)).toNat := by
  have u := G.pattern flat xk xj xi jk
  have v := G.pattern flat xk xj xa jk
  unfold plus;rw [ipAdd]
  unfold ip at *
  rw [G.familySplit xi] at u
  rw [G.familySplit xa] at v
  by_cases e : i = j <;> simp [ik,e,ak,ja.symm,jk] at u v ⊢ <;> omega

-- Add a family of orthonormal directions orthogonal to the row differences.
theorem familyDimension (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a k : α} (xa : G.adj x a) (xk : G.adj x k) (ak : a ≠ k)
    {B : List (Vec α × Vec α)} (flag : Flag (G.family x) B)
    (ann : ∀ p ∈ B, ∀ i ∈ G.nbrs x,
      ip (G.family x) (plus (G.adj i) (G.adj a)) p.1 = 0 ∧
      ip (G.family x) (plus (G.adj i) (G.adj a)) p.2 = 0) :
    2 * G.deg x + B.length ≤ (G.family x).length + 4 := by
  let D := ((G.nbrs x).erase a).erase k
  let U := fun i => plus (G.adj i) (G.adj a)
  let V := G.meet k
  let F := D.map (fun i => (U i,V i))
  let H := D.map (fun i => (V i,U i))
  have nd := G.nbrUnique x
  have nu : D.Nodup := (nd.erase a).erase k
  have h (i) (mi : i ∈ D) : G.adj x i ∧ i ≠ a ∧ i ≠ k := by
    have m : i ∈ (G.nbrs x).erase a := List.erase_subset mi
    exact ⟨G.memNbr.mp (List.erase_subset m),by intro e;subst i;exact nd.not_mem_erase m,
      by intro e;subst i;exact (nd.erase a).not_mem_erase mi⟩
  have dual (i) (mi : i ∈ D) (j) (mj : j ∈ D) :
      ip (G.family x) (U i) (V j) = (decide (i = j)).toNat := by
    obtain ⟨xi,ia,ik⟩ := h i mi
    obtain ⟨xj,ja,jk⟩ := h j mj
    exact G.familyDual flat xa xk xi xj ak ia ik ja jk
  have f : Flag (G.family x) F := flagDual nu U V dual
  have g : Flag (G.family x) H := flagDual nu V U (by
    intro i mi j mj;rw [symIP,dual j mj i mi];simp [eq_comm])
  have t : Flag (G.family x) (B ++ H) := by
    apply triJoin flag g;intro p mp q mq
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mq
    exact (symIP _ _ _).trans (ann p mp i (G.memNbr.mpr (h i mi).1)).1
  have r : Flag (G.family x) (F ++ (B ++ H)) := by
    apply triJoin f t;intro p mp q mq
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mp
    rcases List.mem_append.mp mq with m|m
    · exact (ann q m i (G.memNbr.mpr (h i mi).1)).2
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
    change ip _ (U i) (U j) = 0
    have z (y) : ip (G.family x) (U i) (G.adj y) = 0 := by
      unfold U plus
      rw [ipAdd,G.familyGram flat conn odd (h i mi).1,G.familyGram flat conn odd xa]
      cases G.adj x y <;> rfl
    rw [symIP];change ip _ (plus _ _) _ = 0
    unfold plus;rw [ipAdd,symIP _ (G.adj j),symIP _ (G.adj a)]
    change (ip _ (U i) _ + ip _ (U i) _) % 2 = 0
    rw [z,z]
  have le := triBound (G.familyND x) r
  have m : k ∈ (G.nbrs x).erase a := (List.mem_erase_of_ne ak.symm).mpr (G.memNbr.mpr xk)
  simp only [F,H,D,List.length_append,List.length_map,List.length_erase_of_mem m,
    List.length_erase_of_mem (G.memNbr.mpr xa)] at le
  unfold deg;omega


structure Complement (x b c : α) : Prop where
  left : b ∈ G.family x
  right : c ∈ G.family x
  opp : ∀ i ∈ G.nbrs x, G.adj b i = !G.adj c i

theorem flipComp {x b c : α} (h : G.Complement x b c) : G.Complement x c b :=
  ⟨h.right,h.left,by intro i m;rw [h.opp i m];simp⟩

theorem compMeet (flat : G.Flat) {x b c f : α} (h : G.Complement x b c)
    (mf : f ∈ G.family x) (fb : f ≠ b) (fc : f ≠ c) :
    G.hits (G.supp x b) f % 2 = 1 := by
  have bx := (G.memFamily.mp h.left).1
  obtain ⟨fx,p⟩ := G.memFamily.mp mf
  have e := G.overlap flat bx fx fb.symm
  have t := G.overlap flat (G.memFamily.mp h.right).1 fx fc.symm
  dsimp only at e t
  have s (y) : G.hits (G.supp x y) f =
      total (G.nbrs x) (fun i => (G.adj y i && G.adj f i).toNat) := by
    rw [G.hitRow,supp,crossFilter]
  have q : G.hits (G.supp x b) f + G.hits (G.supp x c) f = G.codeg x f := by
    rw [s,s,← total_add,← G.hitsNbr,G.hitRow]
    apply totalEq;intro i mi
    rw [h.opp i mi];cases G.adj c i <;> cases G.adj f i <;> rfl
  rw [← s] at e t
  have := flat.1 _ _ fx.symm
  omega

theorem compSplit (flat : G.Flat) {x b c f : α} (h : G.Complement x b c)
    (mf : f ∈ G.family x) (fb : f ≠ b) (fc : f ≠ c) :
    ∃ i ∈ G.supp x b, G.adj f i := by
  have := G.compMeet flat h mf fb fc
  obtain ⟨i,m,e⟩ := G.hitsPos.mp (show 0 < G.hits (G.supp x b) f by omega)
  exact ⟨i,m,G.rev e⟩

-- A correction at a single exceptional column in the flatness sum.
theorem correctedTest {x w v a : α} (non : G.adj x w = false) (hv : G.adj x v)
    (va : G.adj v a) (R : List α) (nd : R.Nodup) (even : G.hits R a % 2 = 0)
    (par : ∀ j ∈ G.nbrs w, G.adj v j → j ≠ a → G.hits R j % 2 = 1) :
    (total R (fun y => G.test x y w v) + (G.adj w a).toNat) % 2 =
    ((decide (v ∈ R)).toNat + G.codeg w v) % 2 := by
  have ne : v ≠ w := by intro e;subst v;rw [non] at hv;contradiction
  have h : total R (fun y => G.test x y w v) % 2 =
      total R (fun y => (decide (y=v)).toNat + G.triple v y w) % 2 := by
    apply modEq;intro y _;simp [test,ne,non,eq_comm]
  rw [total_add,countOne R nd v,G.tripleSwap] at h
  have e : (total (G.nbrs w) (fun j => if G.adj v j then G.hits R j else 0) +
      (G.adj w a).toNat) % 2 = total (G.nbrs w) (fun j => (G.adj v j).toNat) % 2 := by
    have d := countOne _ (G.nbrUnique w) a
    simp [G.memNbr] at d
    rw [← d,← total_add]
    apply modEq;intro j m
    by_cases ja : j = a
    · subst j;simp [va];omega
    cases t : G.adj v j with
    | false => simp [ja]
    | true => simpa [ja] using par j m t ja
  rw [G.sumNbr w (G.adj v)] at e
  unfold codeg;omega


theorem compBit (flat : G.Flat) {x b c w : α} (h : G.Complement x b c)
    (non : G.adj x w = false)
    (R : List α) (nd : R.Nodup)
    (par : ∀ f ∈ G.family x, f ≠ b → f ≠ c → G.hits R f % 2 = 1)
    (zero : G.hits R b % 2 = 0)
    {i : α} (mi : i ∈ G.supp x b) :
    (total R (fun y => G.test x y w i) + (G.adj w b).toNat) % 2 =
      (decide (i ∈ R)).toNat := by
  obtain ⟨xi,bi⟩ := G.memSupp.mp mi
  have wi : w ≠ i := by intro e;subst w;rw [non] at xi;contradiction
  rw [G.correctedTest non xi (G.rev bi) R nd zero]
  · have := flat.1 _ _ wi;cases decide (i ∈ R) <;> simp <;> omega
  intro j mj ij jb
  have jx : j ≠ x := by
    intro e;subst j;rw [G.rev (G.memNbr.mp mj)] at non;contradiction
  apply par j (G.inFamily jx xi (G.rev ij)) jb
  intro e;subst j
  rw [h.opp i (G.memNbr.mpr xi),G.rev ij] at bi;contradiction

theorem compXor (flat : G.Flat) {x b c w f : α} (h : G.Complement x b c)
    (mf : f ∈ G.family x) (fb : f ≠ b) (fc : f ≠ c) (wf : G.adj w f) :
    G.adj w b = !G.adj w c := by
  cases t : G.adj x w with
  | true => rw [G.sym w b,G.sym w c];exact h.opp w (G.memNbr.mpr t)
  | false =>
    obtain ⟨i,mi,fi⟩ := G.compSplit flat h mf fb fc
    obtain ⟨j,mj,fj⟩ := G.compSplit flat (G.flipComp h) mf fc fb
    obtain ⟨xi,bi⟩ := G.memSupp.mp mi
    obtain ⟨xj,cj⟩ := G.memSupp.mp mj
    let R := G.supp x b
    have nd : R.Nodup := (G.nbrUnique x).sublist List.filter_sublist
    have zero : G.hits R b % 2 = 0 := by
      rw [G.hitsSelf b R (fun _ m => G.memNbr.mpr (G.memSupp.mp m).2),G.suppLength]
      exact flat.1 _ _ (G.memFamily.mp h.left).1.symm
    have zc : G.hits R c % 2 = 0 := by
      unfold hits
      rw [totalEq (g := fun _ => 0) (by
        intro y my
        obtain ⟨xy,by'⟩ := G.memSupp.mp my
        rw [h.opp y (G.memNbr.mpr xy)] at by'
        rw [G.sym y c];cases d : G.adj c y <;> simp [d] at by' ⊢),
        constantSum,Nat.mul_zero]
    have p := G.compBit flat h t R nd (fun _ => G.compMeet flat h) zero mi
    have q := G.compBit flat (G.flipComp h) t R nd
      (fun z m a d => G.compMeet flat h m d a) zc mj
    have eq : total R (fun y => G.test x y w i) = total R (fun y => G.test x y w j) := by
      apply totalEq;intro y my
      exact flat.2 x y f w i j (G.memSupp.mp my).1 (G.rev wf) xi fi xj fj
    have nj : j ∉ R := by
      intro m;have u := (G.memSupp.mp m).2
      rw [h.opp j (G.memNbr.mpr xj),cj] at u;contradiction
    change i ∈ R at mi
    rw [eq] at p
    cases s : G.adj w b <;> cases u : G.adj w c <;> simp [s,u,mi,nj] at p q ⊢ <;> omega

theorem compBC {x b c : α} (h : G.Complement x b c) : b ≠ c := by
  obtain ⟨_,pos⟩ := G.memFamily.mp h.left
  rw [← G.hitsNbr] at pos
  obtain ⟨i,mi,ib⟩ := G.hitsPos.mp pos
  intro e;subst c
  have := h.opp i mi;rw [G.rev ib] at this;contradiction

theorem compAll (flat : G.Flat) {x b c w f : α} (h : G.Complement x b c)
    (mf : f ∈ G.family x) (wf : G.adj w f) : G.adj w b = !G.adj w c := by
  by_cases wb : G.adj w b = true ∧ G.adj w c = true
  · obtain ⟨_,pos⟩ := G.memFamily.mp h.left
    rw [← G.hitsNbr] at pos
    obtain ⟨i,mi,ib⟩ := G.hitsPos.mp pos
    have ic : G.adj i c = false := by
      have := h.opp i mi;rw [G.rev ib] at this
      rw [G.sym];simpa using this.symm
    have wi : w ≠ i := by intro e;subst w;rw [wb.2] at ic;contradiction
    obtain ⟨j,jb,wj,ij⟩ := G.another flat wi wb.1 ib
    have jx : j ≠ x := by
      intro e;subst j;have := h.opp w (G.memNbr.mpr (G.rev wj))
      rw [G.rev wb.1,G.rev wb.2] at this;contradiction
    have jc : j ≠ c := by intro e;subst j;rw [ic] at ij;contradiction
    have t := G.compXor flat h (G.inFamily jx (G.memNbr.mp mi) (G.rev ij)) jb jc wj
    rw [wb.1,wb.2] at t;contradiction
  by_cases fb : f = b
  · subst f;simp [wf] at wb ⊢;exact wb
  by_cases fc : f = c
  · subst f;simp [wf] at wb ⊢;exact wb
  exact G.compXor flat h mf fb fc wf

#print axioms compAll


def layer (b c : α) := G.nbrs b ++ G.nbrs c

theorem layerND (flat : G.Flat) {x b c : α} (h : G.Complement x b c) :
    (G.layer b c).Nodup := by
  unfold layer List.Nodup
  rw [List.pairwise_append]
  refine ⟨G.nbrUnique b,G.nbrUnique c,?_⟩
  intro i mi j mj e;subst j
  have t := G.compAll flat h h.left (G.rev (G.memNbr.mp mi))
  rw [G.rev (G.memNbr.mp mi),G.rev (G.memNbr.mp mj)] at t;contradiction

theorem inLayer (flat : G.Flat) {x b c w f : α} (h : G.Complement x b c)
    (mf : f ∈ G.family x) (wf : G.adj w f) : w ∈ G.layer b c := by
  have t := G.compAll flat h mf wf
  simp [layer,G.memNbr,G.sym b w,G.sym c w,t]

theorem layerParity (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x b c : α} (h : G.Complement x b c) {w : α} (mw : w ∈ G.layer b c) :
    wt (G.family x) (G.adj w) % 2 = 1 := by
  let R := G.supp x b
  have eq (j) (_m : j ∈ G.V) :
      ((mix G.adj R j && G.adj w j).toNat +
        (decide (j = b) && G.adj w j).toNat +
        (decide (j = c) && G.adj w j).toNat) % 2 =
        (if decide (j ≠ x ∧ 0 < G.codeg x j) then (G.adj w j).toNat else 0) % 2 := by
    have e : (mix G.adj R j).toNat = G.hits R j % 2 := mixEval _ _ _
    have bc := G.compBC h
    by_cases jb : j = b
    · subst j
      rw [G.hitsSelf b R (fun _ n => G.memNbr.mpr (G.memSupp.mp n).2),G.suppLength,
        flat.1 _ _ (G.memFamily.mp h.left).1.symm] at e
      have z : mix G.adj R b = false := by simpa using e
      simp [z,bc,G.memFamily.mp h.left]
    by_cases jc : j = c
    · subst j
      have z : G.hits R c = 0 := by
        by_cases k : G.hits R c = 0
        · exact k
        obtain ⟨i,mi,t⟩ := G.hitsPos.mp (show 0 < G.hits R c by omega)
        obtain ⟨xi,bi⟩ := G.memSupp.mp mi
        rw [h.opp i (G.memNbr.mpr xi),G.rev t] at bi;contradiction
      rw [z] at e
      have zz : mix G.adj R c = false := by simpa using e
      simp [zz,jb,G.memFamily.mp h.right]
    by_cases p : j ≠ x ∧ 0 < G.codeg x j
    · have u := G.compMeet flat h (G.memFamily.mpr p) jb jc
      change G.hits R j % 2 = 1 at u
      rw [u] at e
      have z : mix G.adj R j = true := by simpa using e
      simp [z,jb,jc,p]
    have z : G.hits R j % 2 = 0 := by
      by_cases jx : j = x
      · subst j
        rw [G.hitsSelf x R List.filter_sublist.subset,G.suppLength]
        exact flat.1 _ _ (G.memFamily.mp h.left).1.symm
      by_cases q : G.hits R j = 0
      · rw [q]
      obtain ⟨i,mi,t⟩ := G.hitsPos.mp (show 0 < G.hits R j by omega)
      exact False.elim (p (G.memFamily.mp (G.inFamily jx (G.memSupp.mp mi).1 (G.rev t))))
    rw [z] at e
    have zz : mix G.adj R j = false := by simpa using e
    simp [zz,jb,jc,p]
  have z : ip G.V (mix G.adj R) (G.adj w) = 0 := by
    rw [mixIP];simp [G.rowsOrth flat conn odd,constantSum]
  have p := atDelta G.unique (G.complete b) (G.adj w)
  have q := atDelta G.unique (G.complete c) (G.adj w)
  unfold ip delta at p q
  unfold ip at z
  have t := modEq (L := G.V) eq
  rw [total_add,total_add] at t
  unfold wt family
  rw [sumFiltered,← t]
  have xor : G.adj w b = !G.adj w c := by
    rcases List.mem_append.mp mw with l|l
    · exact G.compAll flat h h.left (G.rev (G.memNbr.mp l))
    exact G.compAll flat h h.right (G.rev (G.memNbr.mp l))
  rw [xor] at p
  cases a : G.adj w c <;> simp [a] at p q <;> omega
#print axioms layerParity


theorem layerSize (flat : G.Flat) (conn : G.Connected) (x b c : α) :
    (G.layer b c).length = 2 * G.deg x := by
  rw [layer,List.length_append]
  change G.deg b + G.deg c = _
  rw [G.regular flat conn b x,G.regular flat conn c x];omega

theorem layerExtra (flat : G.Flat) (conn : G.Connected) {x b c : α}
    (h : G.Complement x b c) (pos : 0 < G.deg x) :
    ∃ w ∈ G.layer b c, G.adj x w = false := by
  apply Classical.byContradiction;intro no
  have t := sizeMono _ (G.nbrs x) (G.layerND flat h) (by
    intro w mw;apply G.memNbr.mpr;cases e : G.adj x w with
    | true => rfl
    | false => exact False.elim (no ⟨w,mw,e⟩))
  rw [G.layerSize flat conn x] at t;change 2 * G.deg x ≤ G.deg x at t;omega

theorem layerGram (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x b c : α} (h : G.Complement x b c) (w : α) (m : w ∈ G.layer b c) :
    ip (G.family x) (G.adj w) (G.adj w) = 1 := by
  simp only [ip,Bool.and_self];exact G.layerParity flat conn odd h m

theorem layerDim (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x b c : α} (h : G.Complement x b c)
    {L : List α} (nd : L.Nodup) (orth : ∀ i ∈ L, ∀ j ∈ L, i ≠ j →
      ip (G.family x) (G.adj i) (G.adj j) = 0)
    (sub : ∀ i ∈ L, i ∈ G.layer b c ∧ G.adj x i = false) :
    2 * G.deg x + (1 + L.length) ≤ (G.family x).length + 4 := by
  obtain ⟨_,p⟩ := G.memFamily.mp h.left
  obtain ⟨_,q⟩ := G.memFamily.mp h.right
  rw [← G.hitsNbr] at p q
  obtain ⟨a,ma,ab⟩ := G.hitsPos.mp p
  obtain ⟨k,mk,kc⟩ := G.hitsPos.mp q
  have xa := G.memNbr.mp ma
  have ak : a ≠ k := by
    intro e;subst k
    have := h.opp a ma;rw [G.rev ab,G.rev kc] at this;contradiction
  have na : a ∉ L := by intro m;rw [(sub a m).2] at xa;contradiction
  have n := List.nodup_cons.mpr ⟨na,nd⟩
  have t : Flag (G.family x) ((a :: L).map (fun i => (G.adj i,G.adj i))) := by
    apply flagDual n
    intro i mi j mj
    rcases List.mem_cons.mp mi with rfl|u
    · rw [G.familyGram flat conn odd xa]
      rcases List.mem_cons.mp mj with rfl|v
      · simp [xa]
      have ne : i ≠ j := by intro e;subst j;contradiction
      simp [ne,(sub j v).2]
    rcases List.mem_cons.mp mj with rfl|v
    · rw [symIP,G.familyGram flat conn odd xa]
      have ne : i ≠ j := by intro e;subst i;contradiction
      simp [ne,(sub i u).2]
    by_cases ne : i = j
    · subst j;rw [G.layerGram flat conn odd h i (sub i u).1];simp
    simp [ne,orth i u j v ne]
  have z := G.familyDimension flat conn odd xa (G.memNbr.mp mk) ak t (by
    intro r mr i mi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mr
    have e : ip (G.family x) (plus (G.adj i) (G.adj a)) (G.adj j) = 0 := by
      unfold plus
      rw [ipAdd,G.familyGram flat conn odd xa,G.familyGram flat conn odd (G.memNbr.mp mi)]
      cases G.adj x j <;> rfl
    exact ⟨e,e⟩)
  simp only [List.length_map,List.length_cons] at z;omega

#print axioms layerDim
end PC90318.Graph
