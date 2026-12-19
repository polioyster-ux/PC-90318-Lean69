import CodeBound

namespace PC90318.Walsh
variable {α β : Type}

theorem sizeMono (L M : List α) (nd : L.Nodup) (sub : L ⊆ M) :
    L.length ≤ M.length := by
  classical
  induction L generalizing M with
  | nil => simp
  | cons a L ih =>
    obtain ⟨nm,nu⟩ := List.nodup_cons.mp nd
    have m := sub (List.mem_cons_self (a := a) (l := L))
    have s : L ⊆ M.erase a := by
      intro b mb
      have ne : b ≠ a := by intro e; subst b; contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ mb))
    have t := ih _ nu s
    rw [List.length_erase_of_mem m] at t
    have := List.length_pos_of_mem m
    simp only [List.length_cons]; omega

structure Many (R : List (Vec α)) (P : Vec α → Prop) (n : Nat) where
  words : List (Vec α)
  nd : words.Nodup
  span : ∀ w ∈ words, Span R w
  property : ∀ w ∈ words, P w
  size : words.length = 2^n

theorem manyBound {R : List (Vec α)} {P : Vec α → Prop} {n : Nat}
    (b : Many R P n) : n ≤ rank R := by
  let c := Classical.choice (enumerateSpan R)
  have e := sizeMono b.words c.words b.nd (by
    intro w mw
    exact (c.exactSpan w).mpr (b.span w mw))
  rw [b.size,c.size] at e
  change n ≤ c.dim
  by_cases h : c.dim + 1 ≤ n
  · have t : 2^(c.dim+1) ≤ 2^n := Nat.pow_le_pow_right (by decide) h
    rw [Nat.pow_succ] at t
    have p : 0 < 2 ^ c.dim := Nat.pow_pos (by decide)
    omega
  · omega

-- Double a set of witnesses along mutually separated directions.
theorem grow {R : List (Vec α)} (A : List β) (nd : A.Nodup)
    (P : Vec α → Prop) (closed : ∀ u v, P u → P v → P (plus u v))
    (U : β → Vec α) (inside : ∀ i ∈ A, Span R (U i) ∧ P (U i))
    (F : β → Vec α → Nat)
    (add : ∀ i ∈ A, ∀ u v, F i (plus u v) = (F i u + F i v) % 2)
    (diag : ∀ i ∈ A, F i (U i) = 1)
    (off : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → F i (U j) = 0)
    {n : Nat} (seed : Many R P n)
    (ann : ∀ i ∈ A, ∀ w ∈ seed.words, F i w = 0) :
    Nonempty (Many R P (n + A.length)) := by
  induction A generalizing n with
  | nil => exact ⟨seed⟩
  | cons a A ih =>
    obtain ⟨na,nu⟩ := List.nodup_cons.mp nd
    have ma : a ∈ a::A := by simp
    have sub : ∀ i ∈ A, i ∈ a::A := fun _ h => List.mem_cons_of_mem _ h
    let B := seed.words ++ seed.words.map (plus (U a))
    have d : B.Nodup := by
      apply List.pairwise_append.mpr
      refine ⟨seed.nd, List.pairwise_map.mpr (List.Pairwise.imp ?_ seed.nd), ?_⟩
      · intro x y ne eq
        have e := congrArg (plus (U a)) eq
        rw [cancelLeft,cancelLeft] at e
        exact ne e
      · intro x hx y hy eq
        obtain ⟨z,hz,ez⟩ := List.mem_map.mp hy
        subst y; subst x
        have e := ann a ma _ hx
        rw [add a ma,diag a ma,ann a ma z hz] at e
        contradiction
    have inc : ∀ w ∈ B, Span R w ∧ P w := by
      intro w hw
      rcases List.mem_append.mp hw with m|m
      · exact ⟨seed.span w m, seed.property w m⟩
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
        exact ⟨.add (inside a ma).1 (seed.span z hz),
          closed _ _ (inside a ma).2 (seed.property z hz)⟩
    let nextSeed : Many R P (n+1) := ⟨B,d,fun w m => (inc w m).1,
      fun w m => (inc w m).2,by
        unfold B; rw [List.length_append,List.length_map,seed.size,Nat.pow_succ]; omega⟩
    have annih : ∀ i ∈ A, ∀ w ∈ nextSeed.words, F i w = 0 := by
      intro i mi w mw
      have im := sub i mi
      rcases List.mem_append.mp mw with m|m
      · exact ann i im w m
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp m
        have ne : i ≠ a := by intro e; subst i; contradiction
        rw [add i im,off i im a ma ne,ann i im z hz]
    rw [List.length_cons,show n + (A.length+1) = n+1+A.length by omega]
    exact ih nu (fun i m => inside i (sub i m)) (fun i m => add i (sub i m))
      (fun i m => diag i (sub i m))
      (fun i m j h => off i (sub i m) j (sub j h)) nextSeed annih


def mix (D : β → Vec α) : List β → Vec α
  | [] => zeroV
  | i::L => plus (D i) (mix D L)

theorem mixIn (D : β → Vec α) (R : List (Vec α)) (L : List β)
    (h : ∀ i ∈ L, Span R (D i)) : Span R (mix D L) := by
  induction L with
  | nil => exact .zero
  | cons i L ih => exact .add (h i (by simp)) (ih (fun j m => h j (by simp [m])))

theorem mixEval (D : β → Vec α) (L : List β) (i : α) :
    (mix D L i).toNat = total L (fun j => (D j i).toNat) % 2 := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    change (D j i ^^ mix D L i).toNat =
      ((D j i).toNat + total L (fun j => (D j i).toNat)) % 2
    cases a : D j i <;> cases b : mix D L i <;>
      simp only [b,Bool.toNat_true,Bool.toNat_false] at ih <;> simp <;> omega

theorem mixIP (D : β → Vec α) (L : List β) (V : List α) (v : Vec α) :
    ip V (mix D L) v = total L (fun i => ip V (D i) v) % 2 := by
  induction L with
  | nil => simp [mix,zeroV,ip,constantSum]; rfl
  | cons i L ih =>
    change ip V (fun j => D i j ^^ mix D L j) v =
      (ip V (D i) v + total L (fun i => ip V (D i) v)) % 2
    rw [ipAdd,ih];omega

theorem countOne [DecidableEq α] (L : List α) (nd : L.Nodup) (x : α) :
    total L (fun y => (decide (y = x)).toNat) = (decide (x ∈ L)).toNat := by
  induction L with
  | nil => simp [total]
  | cons a L ih =>
    obtain ⟨nm,nu⟩ := List.nodup_cons.mp nd
    change (decide (a=x)).toNat + total L (fun y => (decide (y=x)).toNat) = _
    rw [ih nu]
    by_cases h : a = x
    · subst a; simp [nm]
    · simp [h, Ne.symm h]

theorem totalEq {L : List α} {f g : α → Nat} (h : ∀ i ∈ L, f i = g i) :
    total L f = total L g := by unfold total; rw [List.map_congr_left h]

end PC90318.Walsh

namespace PC90318.Graph
open Walsh
variable {α : Type} (G : Graph α) [DecidableEq α]

def meet (a i : α) : Vec α := fun z => G.adj a z && G.adj i z

-- Against the intersection of rows a and i, a neighbour row gives
-- zero on the two endpoints and one on all other neighbours.
theorem pattern (flat : G.Flat) {x a i j : α} (ha : G.adj x a)
    (hi : G.adj x i) (hj : G.adj x j) (ne : i ≠ a) :
    ip G.V (G.adj j) (G.meet a i) =
      if j = a ∨ j = i then 0 else 1 := by
  have eq : ip G.V (G.adj j) (G.meet a i) = G.triple j a i % 2 := by
    simp [ip,meet,triple,Bool.and_assoc]
  rw [eq]
  split
  · next h =>
      have t : G.triple j a i = G.codeg a i := by
        unfold triple codeg
        apply totalEq
        intro z _
        rcases h with e|e <;> subst j <;> cases G.adj a z <;> cases G.adj i z <;> rfl
      rw [t]; exact flat.1 _ _ (Ne.symm ne)
  · next h =>
      exact G.oddTriple flat x a i j ha hi hj (Ne.symm ne)
        (fun e => h (.inl e)) (fun e => h (.inr e))

theorem blockZero (flat : G.Flat) {x a : α} (ha : G.adj x a) :
    ∀ j ∈ G.nbrs x, total (G.block x a) (fun y => (G.adj y j).toNat) % 2 = 0 := by
  · intro j hj
    have xj := G.memNbr.mp hj
    have jx : G.adj j x := by rw [G.sym]; exact xj
    have ne : x ≠ j := by intro e; subst j; simp [G.loopless] at xj
    classical
    have eq : ∀ L : List α, (∀ y ∈ L, G.adj x y) →
        total (L.filter (G.link x a)) (fun y => (G.adj y j).toNat) % 2 =
        (if ∃ y ∈ G.nbrs x, G.adj y j ∧ G.link x a y then
          total L (fun y => (G.adj j y).toNat) % 2 else 0) := by
      intro L
      induction L with
      | nil => simp [total]
      | cons y L ih =>
        intro all
        have h := ih (fun i hi => all i (by simp [hi]))
        have xy := all y (by simp)
        by_cases hit : ∃ w ∈ G.nbrs x, G.adj w j ∧ G.link x a w
        · simp only [if_pos hit] at h ⊢
          obtain ⟨w,hw,wj,lw⟩ := hit
          cases yj : G.adj y j with
          | false =>
            unfold total at *
            cases ly : G.link x a y <;> simp [ly, G.sym j y,yj,h]
          | true =>
            have eq := flat.2 x a j x y w ha jx xy
              (by rw [G.sym]; exact yj) (G.memNbr.mp hw) (by rw [G.sym]; exact wj)
            have ly : G.link x a y := by simpa [link,eq] using lw
            unfold total at *
            simp [ly,G.sym j y,yj]
            <;> omega
        · simp only [if_neg hit] at h ⊢
          unfold total at *
          cases ly : G.link x a y with
          | false => simpa [ly] using h
          | true =>
            have yj : G.adj y j = false := by
              cases e : G.adj y j with
              | false => rfl
              | true => exact False.elim (hit ⟨y,G.memNbr.mpr xy,e,ly⟩)
            simpa [ly,yj] using h
    unfold block
    rw [eq _ (fun y hy => G.memNbr.mp hy),G.sumNbr x (G.adj j)]
    split
    · exact flat.1 x j ne
    · rfl


def probe (x a i : α) : Vec α → Nat :=
  fun w => (ip G.V w (G.meet a i) + (w x).toNat) % 2

def liftPair (x a i : α) : Vec α :=
  plus (mix G.adj (G.V.filter (G.meet a i))) (G.adj x)

omit [DecidableEq α] in
theorem liftIn (x a i : α) : Span (G.V.map G.adj) (G.liftPair x a i) := by
  have row : ∀ j, Span (G.V.map G.adj) (G.adj j) :=
    fun j => .row (List.mem_map.mpr ⟨j,G.complete j,rfl⟩)
  exact .add (mixIn _ _ _ (fun j _ => row j)) (row x)

omit [DecidableEq α] in
theorem transposeLift (x a i j : α) :
    (G.liftPair x a i j).toNat = G.probe x a i (G.adj j) := by
  have e : (mix G.adj (G.V.filter (G.meet a i)) j).toNat =
      ip G.V (G.adj j) (G.meet a i) := by
    rw [mixEval]
    unfold ip
    congr 1
    generalize G.V = L
    induction L with
    | nil => rfl
    | cons b L ih =>
      unfold total at *
      cases hb : G.meet a i b <;> simp [hb,ih,G.sym b j]
  unfold liftPair plus probe
  rw [← e,G.sym j x]
  cases mix G.adj (G.V.filter (G.meet a i)) j <;> cases G.adj x j <;> rfl

theorem onNeighbour (flat : G.Flat) {x a i j : α} (ha : G.adj x a)
    (hi : G.adj x i) (hj : G.adj x j) (ne : i ≠ a) (nj : j ≠ a) :
    (G.liftPair x a i j).toNat = (decide (j=i)).toNat := by
  rw [G.transposeLift]
  unfold probe
  rw [G.pattern flat ha hi hj ne,G.sym j x,hj]
  by_cases same : j = i <;> simp [same,nj]

omit [DecidableEq α] in
theorem probeAdd (x a i : α) (u v : Vec α) :
    G.probe x a i (plus u v) = (G.probe x a i u + G.probe x a i v) % 2 := by
  unfold probe plus
  rw [ipAdd]
  cases u x <;> cases v x <;> simp <;> omega

omit [DecidableEq α] in
theorem probeMix (x a i : α) (L : List α) :
    G.probe x a i (mix G.adj L) = total L (fun j => G.probe x a i (G.adj j)) % 2 := by
  induction L with
  | nil => simp [mix,probe,ip,constantSum,zeroV];rfl
  | cons j L ih =>
    rw [mix,G.probeAdd,ih]
    change _ = (G.probe x a i (G.adj j) + total L _ ) % 2
    omega

structure Good (x : α) (R : List α) : Prop where
  pos : 0 < R.length
  nd : R.Nodup
  inside : R ⊆ G.nbrs x
  vanishes : ∀ j ∈ G.nbrs x, total R (fun y => (G.adj y j).toNat) % 2 = 0

theorem probeBlock (flat : G.Flat) {x a i : α} (ha : G.adj x a)
    (hi : G.adj x i) (ne : i ≠ a) {R : List α}
    (good : G.Good x R) (miss : a ∉ R) :
    G.probe x a i (mix G.adj R) = (decide (i ∈ R)).toNat := by
  have e : total R (fun j => G.probe x a i (G.adj j)) =
      total R (fun j => (decide (j=i)).toNat) := by
    apply totalEq
    intro j mj
    rw [← G.transposeLift]
    exact G.onNeighbour flat ha hi (G.memNbr.mp (good.inside mj)) ne
      (by intro h;subst j;contradiction)
  rw [G.probeMix,e,countOne _ good.nd]
  cases decide (i ∈ R) <;> rfl

def Separate (L : List (List α)) : Prop :=
  ∀ y, total L (fun R => (decide (y ∈ R)).toNat) ≤ 1

omit [DecidableEq α] in
theorem totalMem {γ : Type} (L : List γ) (f : γ → Nat) (i : γ) (hi : i ∈ L) :
    f i ≤ total L f := by
  induction L with
  | nil => simp at hi
  | cons j L ih =>
    change f i ≤ f j + total L f
    rcases List.mem_cons.mp hi with h | h
    · subst j; omega
    · have := ih h; omega

theorem separateFacts {x : α} (L : List (List α))
    (ok : ∀ R ∈ L, G.Good x R) (sep : Separate L) :
    L.Nodup ∧ ∀ R ∈ L, ∀ T ∈ L, R ≠ T → ∀ i ∈ R, i ∉ T := by
  induction L with
  | nil => simp
  | cons R L ih =>
    have sub : ∀ T ∈ L, T ∈ R::L := fun _ h => List.mem_cons_of_mem _ h
    have e (i : α) : (decide (i ∈ R)).toNat +
        total L (fun T => (decide (i ∈ T)).toNat) ≤ 1 := sep i
    have dis (T) (mt : T ∈ L) (i) (mi : i ∈ R) (mj : i ∈ T) : False := by
      have u := e i
      have v := totalMem L (fun B => (decide (i ∈ B)).toNat) T mt
      simp only [mi,mj,decide_true,Bool.toNat_true] at u v
      omega
    have nr : R ∉ L := by
      intro m
      obtain ⟨i,mi⟩ := List.exists_mem_of_ne_nil R
        (List.length_pos_iff.mp (ok R (by simp)).pos)
      exact dis R m i mi mi
    obtain ⟨nu,d⟩ := ih (fun T m => ok T (sub _ m)) (by intro i;have := e i;omega)
    refine ⟨List.nodup_cons.mpr ⟨nr,nu⟩,?_⟩
    intro T mt U mu ne i mi mj
    rcases List.mem_cons.mp mt with h|h <;> rcases List.mem_cons.mp mu with g|g
    · exact ne (h.trans g.symm)
    · subst T; exact dis U g i mi mj
    · subst U; exact dis T h i mj mi
    · exact d T h U g ne i mi mj

theorem manyKernel {x a : α} (flat : G.Flat) (ha : G.adj x a)
    (L : List (List α)) (ok : ∀ R ∈ L, G.Good x R)
    (sep : Separate L) (miss : ∀ R ∈ L, a ∉ R) :
    Nonempty (Many (G.V.map G.adj)
      (fun w => ∀ j ∈ G.nbrs x, w j = false) L.length) := by
  classical
  let P := fun w : Vec α => ∀ j ∈ G.nbrs x, w j = false
  let seed : Many (G.V.map G.adj) P 0 :=
    ⟨[zeroV],by simp,by intro w h; simp at h; subst w; exact .zero,
      by intro w h; simp at h; subst w; intro j _; rfl,rfl⟩
  let pick := fun R : List α => R.headD a
  have pm : ∀ R ∈ L, pick R ∈ R := by
    intro R m
    have h := (ok R m).pos
    cases R with
    | nil => simp at h
    | cons b R => exact List.mem_cons_self
  obtain ⟨nd,dis⟩ := G.separateFacts L ok sep
  have eval : ∀ R ∈ L, ∀ T ∈ L, G.probe x a (pick R) (mix G.adj T) =
      (decide (pick R ∈ T)).toNat := by
    intro R m T t
    have h := pm R m
    exact G.probeBlock flat ha (G.memNbr.mp ((ok R m).inside h))
      (by intro eq; rw [eq] at h; exact miss R m h) (ok T t) (miss T t)
  rw [← Nat.zero_add L.length]
  apply grow L nd P _ (mix G.adj) _ (fun R => G.probe x a (pick R)) _ _ _ seed
  · intro R m w h
    change w ∈ [zeroV] at h
    simp at h; subst w; simp [probe,ip,zeroV,constantSum]
  · intro u v hu hv j mj
    simp [plus,hu j mj,hv j mj]
  · intro R m
    refine ⟨mixIn _ _ _ (by intro i _; exact .row (List.mem_map.mpr ⟨i,G.complete i,rfl⟩)),?_⟩
    intro j mj
    have e := mixEval G.adj R j
    rw [(ok R m).vanishes j mj] at e
    cases b : mix G.adj R j <;> simp [b] at e ⊢
  · intro R _; exact G.probeAdd x a (pick R)
  · intro R m; dsimp only; rw [eval R m R m]; simp [pm R m]
  · intro R m T t ne; dsimp only; rw [eval R m T t]; simp [dis R m T t ne _ (pm R m)]


theorem combine {x a : α} (flat : G.Flat) (ha : G.adj x a)
    (L : List (List α)) (ok : ∀ R ∈ L, G.Good x R)
    (sep : Separate L) (miss : ∀ R ∈ L, a ∉ R) :
    L.length + G.deg x ≤ G.binaryRank + 1 := by
  obtain ⟨B⟩ := G.manyKernel flat ha L ok sep miss
  let seed : Many (G.V.map G.adj) (fun _ => True) L.length :=
    ⟨B.words,B.nd,B.span,fun _ _ => trivial,B.size⟩
  let A := (G.nbrs x).filter (· != a)
  have info : ∀ i ∈ A, G.adj x i ∧ i ≠ a := by
    intro i m
    obtain ⟨mi,ne⟩ := List.mem_filter.mp m
    exact ⟨G.memNbr.mp mi,by intro e; subst i; simp at ne⟩
  have growA : Nonempty (Many (G.V.map G.adj) (fun _ => True) (L.length + A.length)) := by
    apply grow A ((G.nbrUnique x).sublist List.filter_sublist)
      (fun _ => True) (by intros; trivial) (G.liftPair x a)
      (fun i _ => ⟨G.liftIn x a i,trivial⟩) (fun i w => (w i).toNat) _ _ _ seed
    · intro i mi w mw
      have e := B.property w mw i (G.memNbr.mpr (info i mi).1)
      simp [e]
    · intro i _ u v
      dsimp only [plus]
      cases u i <;> cases v i <;> rfl
    · intro i mi
      obtain ⟨hi,ne⟩ := info i mi
      simpa using G.onNeighbour flat ha hi hi ne ne
    · intro i mi j mj ne
      simpa [ne] using G.onNeighbour flat ha (info j mj).1 (info i mi).1
        (info j mj).2 (info i mi).2
  obtain ⟨b⟩ := growA
  have h : L.length + A.length ≤ G.binaryRank := manyBound b
  have e : G.deg x = 1 + A.length := removeLength _ a (G.nbrUnique x) (G.memNbr.mpr ha)
  omega

theorem fullLower {x : α} (flat : G.Flat) (L : List (List α))
    (ok : ∀ R ∈ L, G.Good x R)
    (cover : ∀ i, total L (fun R => (decide (i ∈ R)).toNat) =
      (G.adj x i).toNat) :
    G.deg x + L.length ≤ G.binaryRank + 2 := by
  have sep : Separate L := by
    intro i; rw [cover]; cases G.adj x i <;> decide
  obtain ⟨nd,dis⟩ := G.separateFacts L ok sep
  by_cases ex : ∃ a, G.adj x a
  · obtain ⟨a,ha⟩ := ex
    have pos : 0 < total L (fun R => (decide (a ∈ R)).toNat) := by
      rw [cover,ha]; decide
    obtain ⟨R,mr,h⟩ := (positiveBit L (fun R => decide (a ∈ R))).mp pos
    have ma : a ∈ R := of_decide_eq_true h
    let T := L.filter (fun x => @bne (List α) (instBEqOfDecidableEq) x R)
    have sub : T ⊆ L := fun _ m => (List.mem_filter.mp m).1
    have sp : Separate T := by
      intro i
      have e := splitPoint L R nd mr (fun B => (decide (i ∈ B)).toNat)
      have := sep i
      unfold T; omega
    have r := G.combine flat ha T (fun i m => ok i (sub m)) sp (by
      intro U mu
      have ne : R ≠ U := by
        intro e; subst U; simp [T] at mu
      exact dis R mr U (sub mu) ne a ma)
    have len : L.length = 1 + T.length := removeLength L R nd mr
    omega
  · have empty : G.nbrs x = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i _ h; exact ex ⟨i,h⟩
    have z : L = [] := by
      apply Classical.byContradiction; intro ne
      obtain ⟨R,m⟩ := List.exists_mem_of_ne_nil L ne
      obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil R (List.length_pos_iff.mp (ok R m).pos)
      exact ex ⟨a,G.memNbr.mp ((ok R m).inside ha)⟩
    simp [deg,empty,z]

#print axioms fullLower


omit [DecidableEq α] in
theorem totalAppend {γ : Type} (L M : List γ) (f : γ → Nat) :
    total (L ++ M) f = total L f + total M f := by
  induction L with
  | nil => simp [total]
  | cons a L ih =>
    unfold total at *
    simp only [List.cons_append,List.map_cons,List.sum_cons,ih,Nat.add_assoc]

def inactive (x : α) := (G.nbrs x).filter (fun a => !decide (0 < G.codeg x a))

omit [DecidableEq α] in
theorem singletonGood {x i : α} (m : i ∈ G.inactive x) : G.Good x [i] := by
  obtain ⟨mi,ni⟩ := List.mem_filter.mp m
  refine ⟨by simp, by simp, by simpa using mi, ?_⟩
  intro j mj
  have z : G.adj i j = false := by
    cases e : G.adj i j with
    | false => rfl
    | true =>
      have t : 0 < G.codeg x i := (positiveBit G.V
        (fun k => G.adj x k && G.adj i k)).mpr
          ⟨j,G.complete j,by simp [e,G.memNbr.mp mj]⟩
      simp [t] at ni
  simp [total,z]

theorem rankLower (flat : G.Flat) {x : α} {L : List (List α)}
    (cover : G.Cover x (fun y => decide (0 < G.codeg x y)) L) :
    G.deg x + (L.length + (G.deg x - L.flatten.length)) ≤ G.binaryRank + 2 := by
  let S := (G.inactive x).map (fun i => [i])
  have size : S.length = G.deg x - L.flatten.length := by
    have e := splitFilter (G.nbrs x) (fun _ => true) (fun i => decide (0 < G.codeg x i))
    rw [List.filter_eq_self.mpr (show ∀ i ∈ G.nbrs x, true = true by simp)] at e
    simp at e
    unfold S inactive deg
    rw [List.length_map,cover.2.2]
    omega
  have ok : ∀ R ∈ L, G.Good x R := by
    intro R m
    obtain ⟨a,ma,_,rfl⟩ := cover.1 R m
    have ha := G.memNbr.mp ma
    exact ⟨List.length_pos_of_mem (G.selfLink flat x a ha),
      (G.nbrUnique x).sublist List.filter_sublist,fun _ h => (List.mem_filter.mp h).1,
      G.blockZero flat ha⟩
  rw [← size,← List.length_append]
  apply G.fullLower flat
  · intro R m
    rcases List.mem_append.mp m with h|h
    · exact ok R h
    · obtain ⟨i,mi,rfl⟩ := List.mem_map.mp h
      exact G.singletonGood mi
  · intro i
    rw [totalAppend]
    have e : total S (fun R => (decide (i ∈ R)).toNat) =
        (decide (i ∈ G.inactive x)).toNat := by
      rw [← countOne (G.inactive x) ((G.nbrUnique x).sublist List.filter_sublist) i]
      unfold S total
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro y _
      simp [eq_comm]
    rw [e]
    by_cases h : i ∈ G.nbrs x
    · rw [cover.2.1 i h,G.memNbr.mp h]
      by_cases c : 0 < G.codeg x i <;> simp [inactive,h,c]
    · have nn : G.adj x i = false := by
        cases e : G.adj x i with
        | false => rfl
        | true => exact False.elim (h (G.memNbr.mpr e))
      have z : total L (fun R => (decide (i ∈ R)).toNat) = total L (fun _ => 0) := by
        apply totalEq
        intro R m
        have ne : i ∉ R := fun k => h ((ok R m).inside k)
        simp [ne]
      rw [z]
      simp [constantSum,inactive,h,nn]

#print axioms rankLower


-- The rest of the proof can use this estimate without a rank hypothesis.
theorem degreePlusBlocks (flat : G.Flat) (conn : G.Connected)
    (odd : G.V.length % 2 = 1) (small : G.V.length ≤ 61)
    {x : α} {L : List (List α)}
    (cover : G.Cover x (fun y => decide (0 < G.codeg x y)) L) :
    G.deg x + (L.length + (G.deg x - L.flatten.length)) ≤ 31 := by
  have := G.rankLower flat cover
  have := G.adjacencyRank flat conn odd small
  omega

#print axioms degreePlusBlocks

structure LocalInputs (n r t q : Nat) (sizes : List Nat) where
  d : Nat
  m : Nat
  a : Nat
  least : (∀ s ∈ sizes, a ≤ s) ∧ (0 < q → a ∈ sizes)
  atLeastFour : 4 ≤ q + (r-t)

  distance : 1 + r + d ≤ n
  cut : d ≤ 2*r → q ≥ 3
  three : 0 < q → a = 3 → m + 3*r ≤ d + 9
  five : 0 < q → a = 5 → m + 3*r ≤ d + 13
  missing : q ≥ 2 → Missing (q + (r-t)) m
  four : q + (r-t) = 4 → q = 2 → Four a (t-a) d
  six : ∀ h : q ≥ 2, r = 16 → q + (r-t) = 6 → q = 2 → a = 5 → t-a = 7 →
    Six m (missing h).s


theorem reductionLocal (flat : G.Flat) (conn : G.Connected)
    (odd : G.V.length % 2 = 1) (base : α)
    (degree : 16 ≤ G.deg base)
    (data : ∀ x L, G.Cover x (fun y => decide (0 < G.codeg x y)) L →
       Nonempty (LocalInputs G.V.length (G.deg x) L.flatten.length
          L.length (L.map List.length))) : 63 ≤ G.V.length := by
  by_cases small : G.V.length ≤ 61
  · let k := G.binaryRank
    have rank : k ≤ 29 := G.adjacencyRank flat conn odd small
    obtain ⟨x,L,cover,even,sizes,_⟩ := G.blockSelection flat odd
    obtain ⟨w⟩ := data x L cover
    have mul := G.degreeFour flat conn odd x
    have reg := G.regular flat conn base x
    have tl : L.flatten.length ≤ G.deg x := by
      rw [cover.2.2]
      exact List.length_filter_le _ _
    have est := sizeEstimates L w.a (by
      intro b hb
      exact ⟨(sizes b hb).1,w.least.1 _ (List.mem_map.mpr ⟨b,hb,rfl⟩)⟩)
    have nz : 0 < L.length := by
      by_cases e : L.length = 0
      · have z : L.flatten.length = 0 := by
          have nil := List.length_eq_zero_iff.mp e
          simp [nil]
        have := G.rankLower flat cover
        omega
      · omega
    have least := w.least.2 nz
    obtain ⟨R,hR,eq⟩ := List.mem_map.mp least
    have ha := sizes R hR
    have loc : Local G.V.length (G.deg x) G.binaryRank L.flatten.length := {
      p := L.length + (G.deg x - L.flatten.length)
      q := L.length
      a := w.a
      d := w.d
      m := w.m
      blocks := ⟨w.atLeastFour,by omega,by omega⟩
      lowerRank := G.rankLower flat cover
      distance := w.distance
      parity := est.1
      sizes := by omega
      minimumSize := by intro _; omega
      minSum := by
        intro h
        have b := Nat.mul_le_mul_left w.a h
        rw [Nat.mul_comm w.a 2] at b
        exact Nat.le_trans b est.2
      fourSum := by
        intro h
        have b := Nat.mul_le_mul_left w.a h
        rw [Nat.mul_comm w.a 4] at b
        exact Nat.le_trans b est.2
      noLarge := by omega
      cut := w.cut
      three := w.three nz
      five := w.five nz
      missing := w.missing
      four := w.four
      six := w.six
    }
    exact False.elim (localExclusion loc (by omega) mul small rank (by omega))
  · omega


#print axioms reductionLocal
end PC90318.Graph


