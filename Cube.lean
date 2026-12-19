import Squares

namespace PC90318.Graph
open Walsh
variable {α β : Type} (G : Graph α) [DecidableEq α]

-- Enumerate the action of the binary cube, retaining multiplicities.
omit [DecidableEq α] in
theorem cubeList (move : α → β → β) (P : β → Prop) (s : β) (hs : P s)
    (D : List α) (stable : ∀ i ∈ D, ∀ t, P t → P (move i t))
    (inv : ∀ i ∈ D, ∀ t, P t → move i (move i t) = t)
    (comm : ∀ i ∈ D, ∀ j ∈ D, ∀ t, P t → move i (move j t) = move j (move i t)) :
    ∃ C : List β, C.length = 2^D.length ∧ s ∈ C ∧ (∀ t ∈ C, P t) ∧
      ∀ i ∈ D, ∀ f : β → Nat, total C f = total C (fun t => f (move i t)) := by
  induction D with
  | nil => exact ⟨[s],by simp,by simp,by simpa,by simp⟩
  | cons i D ih =>
    have mi : i ∈ i :: D := by simp
    have sub : ∀ j ∈ D, j ∈ i :: D := fun _ h => List.mem_cons_of_mem _ h
    obtain ⟨L,h,m,ok,bal⟩ := ih (fun j n => stable j (sub j n)) (fun j n => inv j (sub j n))
      (fun j n k l => comm j (sub j n) k (sub k l))
    refine ⟨L ++ L.map (move i),by simp [h,Nat.pow_succ,Nat.mul_two],
      List.mem_append.mpr (.inl m),?_,?_⟩
    · intro t mt
      rcases List.mem_append.mp mt with k|k
      · exact ok t k
      obtain ⟨v,mv,rfl⟩ := List.mem_map.mp k
      exact stable i mi v (ok v mv)
    intro j mj f
    rw [totalAppend,totalAppend,mapTotal,mapTotal]
    rcases List.mem_cons.mp mj with rfl|n
    · rw [Nat.add_comm];congr 1
      apply totalEq;intro v mv;rw [inv _ mi v (ok v mv)]
    rw [bal j n f,bal j n (fun v => f (move i v))]
    congr 1;apply totalEq;intro v mv
    rw [comm i mi j mj v (ok v mv)]

abbrev Frame (α : Type) := α × (α → α)

def Numbered (D : List α) (s : Frame α) : Prop :=
  (∀ i ∈ D, G.Thin s.1 (s.2 i)) ∧
  (∀ y, G.Thin s.1 y → total D (fun i => (decide (s.2 i = y)).toNat) = 1)

noncomputable def move (D : List α) (i : α) (s : Frame α) : Frame α :=
  (s.2 i,fun j => if j ∈ D then G.turn s.1 (s.2 i) (s.2 j) else s.2 j)

theorem numberedMove (flat : G.Flat) {D : List α} {i : α} (mi : i ∈ D)
    {s : Frame α} (h : G.Numbered D s) : G.Numbered D (G.move D i s) := by
  have u := h.1 i mi
  constructor
  · intro j mj
    simpa [move,mj] using G.moveThin flat u (h.1 j mj)
  · intro y hy
    change G.Thin (s.2 i) y at hy
    have v := G.reverseThin flat u
    rw [← h.2 _ (G.moveThin flat v hy)]
    apply totalEq;intro j mj
    have e : G.turn s.1 (s.2 i) (s.2 j) = y ↔ s.2 j = G.turn (s.2 i) s.1 y := by
      constructor
      · intro t;rw [← t,G.moveBack flat u (h.1 j mj).1]
      · intro t;rw [t,G.moveBack flat v hy.1]
    simp [move,mj,e]

theorem moveInv (flat : G.Flat) {D : List α} {i : α} (mi : i ∈ D)
    {s : Frame α} (h : G.Numbered D s) : G.move D i (G.move D i s) = s := by
  apply Prod.ext
  · simp [move,mi,G.turnSelf]
  · funext j
    by_cases m : j ∈ D
    · simp [move,mi,m,G.turnSelf,G.moveBack flat (h.1 i mi) (h.1 j m).1]
    simp [move,m]

theorem moveComm (flat : G.Flat) {D : List α} {i j : α} (mi : i ∈ D) (mj : j ∈ D)
    {s : Frame α} (h : G.Numbered D s) :
    G.move D i (G.move D j s) = G.move D j (G.move D i s) := by
  apply Prod.ext
  · simp [move,mi,mj,G.turnSym flat (h.1 i mi) (h.1 j mj)]
  · funext l
    by_cases m : l ∈ D
    · simp only [move,mi,mj,m,if_true]
      exact G.squareMove flat (h.1 j mj) (h.1 i mi) (h.1 l m)
    simp [move,m]

def fiber (C : List (Frame α)) (x : α) := total C (fun s => (decide (s.1 = x)).toNat)

theorem fiberEq (flat : G.Flat) {D : List α} {C : List (Frame α)}
    (ok : ∀ s ∈ C, G.Numbered D s)
    (bal : ∀ i ∈ D, ∀ f : Frame α → Nat, total C f = total C (fun t => f (G.move D i t)))
    {x y : α} (e : G.Thin x y) : fiber C x = fiber C y := by
  let f := fun (x y i : α) (s : Frame α) =>
    (decide (s.1 = x) && decide (s.2 i = y)).toNat
  have count (a b) (ab : G.Thin a b) :
      fiber C a = total D (fun i => total C (f a b i)) := by
    rw [swapTotal D C (f a b)]
    apply totalEq;intro s m
    by_cases h : s.1 = a
    · subst a;simpa [f] using ((ok s m).2 b ab).symm
    simp [f,h,constantSum]
  rw [count x y e,count y x (G.reverseThin flat e)]
  apply totalEq;intro i mi
  rw [bal i mi (f x y i)]
  apply totalEq;intro s _
  simp [f,move,mi,G.turnSelf,Bool.and_comm]

inductive Path (x : α) : α → Prop
  | start : Path x x
  | step {y z : α} : Path x y → G.Thin y z → Path x z

theorem cubeOrbit (flat : G.Flat) (x : α) :
    ∃ (C : List (Frame α)) (n : Nat), C.length = 2^n ∧
      0 < fiber C x ∧ (∀ s ∈ C, G.Path x s.1) ∧
      ∀ y, G.Path x y → fiber C x = fiber C y := by
  classical
  let D := G.V.filter (fun y => decide (G.Thin x y))
  let s : Frame α := (x,id)
  let P := fun t : Frame α => G.Numbered D t ∧ G.Path x t.1
  have hs : P s := by
    refine ⟨⟨?_,?_⟩,.start⟩
    · intro i mi;exact of_decide_eq_true (List.mem_filter.mp mi).2
    · intro y hy
      change total D (fun i => (decide (i = y)).toNat) = 1
      rw [countOne D (G.unique.sublist List.filter_sublist)]
      simpa [D,G.complete] using hy
  obtain ⟨C,len,m,ok,bal⟩ := cubeList (G.move D) P s hs D
    (fun i mi _ h => ⟨G.numberedMove flat mi h.1,.step h.2 (h.1.1 i mi)⟩)
    (fun _ mi _ h => G.moveInv flat mi h.1)
    (fun _ mi _ mj _ h => G.moveComm flat mi mj h.1)
  refine ⟨C,D.length,len,?_,fun t mt => (ok t mt).2,?_⟩
  · have le := totalMem C (fun t => (decide (t.1 = x)).toNat) s m
    simpa [s,fiber] using le
  intro y h
  induction h with
  | start => rfl
  | step _ e ih => exact ih.trans (G.fiberEq flat (fun t mt => (ok t mt).1) bal e)



theorem oddFactor {n a b : Nat} (h : a * b = 2^n) (odd : a % 2 = 1) : a = 1 := by
  induction n generalizing b with
  | zero =>
    apply Nat.eq_one_of_dvd_one
    exact ⟨b,h.symm⟩
  | succ n ih =>
    rw [Nat.pow_succ] at h
    have e : (a*b) % 2 = 0 := by omega
    rw [Nat.mul_mod,odd,Nat.one_mul] at e
    have k : b = b / 2 * 2 := by omega
    apply ih (b := b / 2)
    rw [k,← Nat.mul_assoc] at h
    omega

theorem fiberTotal {L : List α} (nd : L.Nodup) (C : List (Frame α))
    (sub : ∀ t ∈ C, t.1 ∈ L) : total L (fiber C) = C.length := by
  unfold fiber
  rw [swapTotal L C (fun y t => (decide (t.1 = y)).toNat)]
  rw [totalEq (g := fun _ => 1) (by
    intro t mt
    rw [totalEq (g := fun i => (decide (i = t.1)).toNat) (by intro i _;simp [eq_comm]),
      countOne L nd];simp [sub t mt]),constantSum,Nat.mul_one]

theorem componentEven (flat : G.Flat) {x y : α} (e : G.Thin x y)
    {L : List α} (nd : L.Nodup) (all : ∀ i, i ∈ L ↔ G.Path x i) :
    L.length % 2 = 0 := by
  obtain ⟨C,n,len,_,sub,h⟩ := G.cubeOrbit flat x
  have t := fiberTotal nd C (fun s m => (all _).mpr (sub s m))
  rw [totalEq (g := fun _ => fiber C x) (by
    intro i mi;exact (h i ((all i).mp mi)).symm),constantSum,len] at t
  have mx := (all x).mpr .start
  have my := (all y).mpr (.step .start e)
  have ne : y ≠ x := by intro k;subst y;have := e.1;simp [G.loopless] at this
  have m : y ∈ L.filter (· != x) := List.mem_filter.mpr ⟨my,by simp [ne]⟩
  have := List.length_pos_of_mem m
  have := removeLength _ x nd mx
  by_cases odd : L.length % 2 = 1
  · have := oddFactor t odd;omega
  omega

theorem degreeNotFour (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (x : α) : G.deg x ≠ 4 := by
  intro r
  have pos : 0 < (G.nbrs x).length := by change 0 < G.deg x;omega
  obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp pos)
  have reach (y) : G.Path x y := by
    induction conn x y with
    | refl => exact .start
    | @step a b _ e ih =>
      exact .step ih (G.allThinFour flat conn ((G.regular flat conn x a).symm.trans r) e)
  have := G.componentEven flat (G.allThinFour flat conn r (G.memNbr.mp m))
    G.unique (fun j => ⟨fun _ => reach j,fun _ => G.complete j⟩)
  omega

#print axioms componentEven
#print axioms degreeNotFour

omit [DecidableEq α] in
theorem pathTrans {x y z : α} (h : G.Path x y) (k : G.Path y z) : G.Path x z := by
  induction k with
  | start => exact h
  | step _ e ih => exact .step ih e

theorem pathSym (flat : G.Flat) {x y : α} (h : G.Path x y) : G.Path y x := by
  induction h with
  | start => exact .start
  | step _ e ih => exact G.pathTrans (.step .start (G.reverseThin flat e)) ih

theorem thinParity (flat : G.Flat) (f : α → Nat)
    (constant : ∀ x y, G.Thin x y → f x = f y)
    (vanish : ∀ x, (∀ y, ¬ G.Thin x y) → f x % 2 = 0) :
    total G.V f % 2 = 0 := by
  classical
  have aux (n : Nat) (L : List α) (nd : L.Nodup) (len : L.length ≤ n)
      (closed : ∀ x ∈ L, ∀ y, G.Path x y → y ∈ L) : total L f % 2 = 0 := by
    induction n generalizing L with
    | zero =>
      have h := List.length_eq_zero_iff.mp (show L.length = 0 by omega)
      simp [h,total]
    | succ n ih =>
      by_cases empty : L = []
      · simp [empty,total]
      obtain ⟨x,mx⟩ := List.exists_mem_of_ne_nil L empty
      let p := fun y => decide (G.Path x y)
      let A := L.filter p
      let B := L.filter (fun y => !p y)
      have all (y) : y ∈ A ↔ G.Path x y := by
        simp [A,p];exact fun h => closed x mx y h
      have m := (all x).mpr .start
      have size := splitFilter L (fun _ => true) p
      rw [List.filter_eq_self.mpr (show ∀ i ∈ L, true = true by simp)] at size
      simp at size
      have b : total B f % 2 = 0 := by
        apply ih _ (nd.sublist List.filter_sublist)
        · have := List.length_pos_of_mem m
          change 0 < (L.filter (fun i => p i)).length at this;omega
        intro y my z yz
        obtain ⟨yl,ny⟩ := List.mem_filter.mp my
        refine List.mem_filter.mpr ⟨closed y yl z yz,?_⟩
        simp [p] at ny ⊢
        exact fun h => ny (G.pathTrans h (G.pathSym flat yz))
      have a : total A f % 2 = 0 := by
        have eq (y) (h : G.Path x y) : f x = f y := by
          induction h with
          | start => rfl
          | step _ e t => exact t.trans (constant _ _ e)
        rw [totalEq (g := fun _ => f x) (by intro y my;exact (eq y ((all y).mp my)).symm),
          constantSum,Nat.mul_mod]
        by_cases thin : ∃ y, G.Thin x y
        · obtain ⟨y,e⟩ := thin
          rw [G.componentEven flat e (nd.sublist List.filter_sublist) all];simp
        · rw [vanish x (fun y h => thin ⟨y,h⟩)];simp
      have sum : total L f = total A f + total B f := by
        unfold A B
        rw [sumFiltered,sumFiltered,← total_add]
        apply totalEq;intro i _;cases p i <;> simp
      omega
  exact aux _ _ G.unique (Nat.le_refl _) (fun _ _ y _ => G.complete y)

theorem nonzeroDegree (conn : G.Connected) (order : 3 < G.V.length) (x : α) : 0 < G.deg x := by
  by_cases z : G.nbrs x = []
  · have eq (y) : y = x := by
      induction conn x y with
      | refl => rfl
      | @step a b _ e ih =>
        subst a
        have := G.memNbr.mpr e
        simp [z] at this
    have := sizeMono _ [x] G.unique (by intro i _;simp [eq i])
    simp at this;omega
  exact Nat.pos_of_ne_zero (fun e => z (List.length_eq_zero_iff.mp e))

theorem remainingDegrees (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (order : 3 < G.V.length) (small : G.V.length ≤ 61) (x : α) :
    G.deg x = 8 ∨ G.deg x = 12 := by
  have := G.degreeFour flat conn odd x
  have := G.degreeNotFour flat conn odd x
  have := G.nonzeroDegree conn order x
  have := G.degreeSixteen63 flat conn odd x
  omega

#print axioms thinParity
#print axioms remainingDegrees

theorem noThinVertex (flat : G.Flat) (odd : G.V.length % 2 = 1) :
    ∃ x, ∀ i, ¬ G.Thin x i := by
  apply Classical.byContradiction;intro no
  have h := G.thinParity flat (fun _ => 1) (fun _ _ _ => rfl)
    (fun x hx => False.elim (no ⟨x,hx⟩))
  rw [constantSum,Nat.mul_one,odd] at h;contradiction

theorem residual (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (order : 3 < G.V.length) (small : G.V.length ≤ 61) :
    ∃ x, (G.deg x = 8 ∨ G.deg x = 12) ∧
      ∀ i ∈ G.nbrs x, ∃ j ∈ G.nbrs x, i ≠ j ∧ 4 ≤ G.codeg i j := by
  obtain ⟨x,no⟩ := G.noThinVertex flat odd
  refine ⟨x,G.remainingDegrees flat conn odd order small x,?_⟩
  intro i mi
  apply Classical.byContradiction;intro h
  apply no i
  refine ⟨G.memNbr.mp mi,?_⟩
  intro j xj ne
  have := G.positiveEven flat ne (G.rev (G.memNbr.mp mi)) (G.rev xj)
  have := flat.1 i j ne
  have lt : ¬4 ≤ G.codeg i j := fun k => h ⟨j,G.memNbr.mpr xj,ne,k⟩
  omega

#print axioms residual
#check residual
end PC90318.Graph



