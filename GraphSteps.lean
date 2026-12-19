import PC90318

namespace PC90318
variable {α β : Type}

theorem splitPoint [DecidableEq α] (L : List α) (a : α)
    (nd : L.Nodup) (ha : a ∈ L) (f : α → Nat) :
    total L f = f a + total (L.filter (· != a)) f := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    obtain ⟨nb, nl⟩ := List.nodup_cons.mp nd
    by_cases h : b = a
    · subst b
      have e : L.filter (· != a) = L := List.filter_eq_self.mpr (by
        intro i hi
        have ne : i ≠ a := by intro eq; subst i; contradiction
        simp [ne])
      simp [total, e]
    · have eq := ih nl (by simpa [Ne.symm h] using ha)
      unfold total at *
      simp [h,eq,Nat.add_left_comm]

theorem removeLength [DecidableEq α] (L : List α) (a : α)
    (nd : L.Nodup) (ha : a ∈ L) :
    L.length = 1 + (L.filter (· != a)).length := by
  have one : ∀ l : List α, total l (fun _ => 1) = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih =>
      unfold total at *
      simp [ih, Nat.add_comm]
  simpa only [one] using splitPoint L a nd ha (fun _ => 1)

def ip (B : List β) (u v : β → Bool) : Nat :=
  total B (fun j => (u j && v j).toNat) % 2

theorem ipAdd (B : List β) (u w v : β → Bool) :
    ip B (fun j => u j ^^ w j) v = (ip B u v + ip B w v) % 2 := by
  induction B with
  | nil => rfl
  | cons a B ih =>
    unfold ip total at *
    simp only [List.map_cons, List.sum_cons] at *
    cases u a <;> cases w a <;> cases v a <;> simp only [Bool.and_true,
      Bool.and_false, Bool.false_and, Bool.true_and, Bool.false_xor,
      Bool.true_xor, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] <;> omega

-- Eliminate a pivot row, modifying only the primal family.
theorem dualBound [DecidableEq α] (A : List α) (B : List β)
    (nd : A.Nodup) (U V : α → β → Bool)
    (dual : ∀ i ∈ A, ∀ j ∈ A, ip B (U i) (V j) = (decide (i = j)).toNat) :
    A.length ≤ B.length := by
  induction B generalizing A U with
  | nil =>
    cases A with
    | nil => exact Nat.le_refl _
    | cons i A =>
      have h := dual i (by simp) i (by simp)
      simp [ip,total] at h
  | cons b B ih =>
    by_cases piv : ∃ k ∈ A, U k b = true
    · obtain ⟨k,hk,hb⟩ := piv
      let S := A.filter (· != k)
      let W := fun i j => if U i b then U i j ^^ U k j else U i j
      have h : S.length ≤ B.length := by
        apply ih S (nd.sublist (List.filter_sublist)) W
        intro i hi j hj
        have mi := (List.mem_filter.mp hi).1
        have mj := (List.mem_filter.mp hj).1
        have ne : k ≠ j := by
          intro e; subst j; simp [S] at hj
        have z : W i b = false := by simp [W,hb]
        have drop : ip (b::B) (W i) (V j) = ip B (W i) (V j) := by
          simp [ip,total,z]
        rw [← drop]
        have e := dual i mi j mj
        have ez := dual k hk j mj
        simp [ne] at ez
        by_cases c : U i b = true
        · have eq : W i = fun t => U i t ^^ U k t := by funext t; simp [W,c]
          rw [eq,ipAdd,e,ez]
          cases decide (i = j) <;> rfl
        · have eq : W i = U i := by funext t; simp [W,c]
          rw [eq,e]
      rw [removeLength A k nd hk,List.length_cons]
      unfold S at h
      omega
    · have h : A.length ≤ B.length := by
        apply ih A nd U
        intro i hi j hj
        have z : U i b = false := by
          cases he : U i b with
          | false => rfl
          | true => exact False.elim (piv ⟨i,hi,he⟩)
        simpa [ip,total,z] using dual i hi j hj
      simp only [List.length_cons]; omega


namespace Graph
variable (G : Graph α)

def nbrs (x : α) := G.V.filter (G.adj x)
def deg (x : α) := (G.nbrs x).length

theorem memNbr {x y : α} : y ∈ G.nbrs x ↔ G.adj x y = true := by
  simp [nbrs, G.complete]

theorem sumNbr (x : α) (f : α → Bool) :
    total (G.nbrs x) (fun z => (f z).toNat) =
    total G.V (fun z => (G.adj x z && f z).toNat) := by
  unfold nbrs total
  generalize G.V = L
  induction L with
  | nil => rfl
  | cons a L ih => cases h : G.adj x a <;> simp [h,ih,Nat.add_comm]

theorem nbrUnique (x : α) : (G.nbrs x).Nodup :=
  G.unique.sublist List.filter_sublist

variable [DecidableEq α]

theorem edgeLe (flat : G.Flat) (x y : α) (hxy : G.adj x y) :
    G.deg y ≤ G.deg x := by
  have hyx : G.adj y x := by rw [G.sym]; exact hxy
  unfold deg
  rw [removeLength _ x (G.nbrUnique y) (G.memNbr.mpr hyx),
      removeLength _ y (G.nbrUnique x) (G.memNbr.mpr hxy)]
  apply Nat.add_le_add_left
  apply dualBound _ _ ((G.nbrUnique y).sublist List.filter_sublist) G.adj G.adj
  intro i hi j hj
  obtain ⟨mi,ni⟩ := List.mem_filter.mp hi
  obtain ⟨mj,nj⟩ := List.mem_filter.mp hj
  have xi : x ≠ i := by intro e; subst i; simp at ni
  have xj : x ≠ j := by intro e; subst j; simp at nj
  have yi := G.memNbr.mp mi
  have yj := G.memNbr.mp mj
  have iy : G.adj i y := by rw [G.sym]; exact yi
  have jy : G.adj j y := by rw [G.sym]; exact yj
  have eq := splitPoint _ y (G.nbrUnique x) (G.memNbr.mpr hxy)
    (fun z => (G.adj i z && G.adj j z).toNat)
  have ex := G.sumNbr x (fun z => G.adj i z && G.adj j z)
  rw [ex] at eq
  unfold ip
  by_cases same : i = j
  · subst j
    have e := flat.1 x i xi
    simp [codeg] at e
    simp [iy] at eq
    simp at ex
    simp
    omega
  · have e := G.oddTriple flat y i j x yi yj hyx same xi xj
    simp only [triple, Bool.and_assoc] at e
    simp [iy,jy] at eq
    simp [same]
    omega

inductive Walk : α → α → Prop
  | refl (x) : Walk x x
  | step {x y z} : Walk x y → G.adj y z → Walk x z

def Connected := ∀ x y, G.Walk x y

theorem regular (flat : G.Flat) (connected : G.Connected) (x y : α) :
    G.deg x = G.deg y := by
  induction connected x y with
  | refl => rfl
  | @step b c _ h ih =>
    have h' : G.adj c b := by rw [G.sym]; exact h
    exact ih.trans (Nat.le_antisymm (G.edgeLe flat c b h') (G.edgeLe flat b c h))

#print axioms regular


omit [DecidableEq α] in
theorem degTotal (x : α) : G.deg x = total G.V (fun z => (G.adj x z).toNat) := by
  unfold deg nbrs total
  generalize G.V = L
  induction L with
  | nil => rfl
  | cons a L ih => cases h : G.adj x a <;> simp [h,ih,Nat.add_comm]

end Graph

theorem swapTotal (L : List α) (R : List β) (f : α → β → Nat) :
    total L (fun x => total R (f x)) =
    total R (fun y => total L (fun x => f x y)) := by
  induction L with
  | nil =>
    change 0 = total R (fun _ => 0)
    induction R with
    | nil => rfl
    | cons a R ih => simp [total] at *; exact ih
  | cons a L ih =>
    change total R (f a) + total L (fun x => total R (f x)) =
      total R (fun y => f a y + total L (fun x => f x y))
    rw [ih, total_add]

theorem constantSum (L : List α) (n : Nat) :
    total L (fun _ => n) = L.length * n := by
  induction L with
  | nil => simp [total]
  | cons a L ih =>
    unfold total at *
    simp [ih,Nat.succ_mul,Nat.add_comm]

-- Twice the count of unordered pairs of selected vertices is k*(k-1).
def wedges (f : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => total xs (fun y => (f x && f y).toNat) + wedges f xs

theorem twiceWedges (f : α → Bool) (L : List α) :
    let k := total L (fun y => (f y).toNat)
    2 * wedges f L + k = k * k := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases h : f a with
    | false =>
      simp only [wedges,h,Bool.false_and,Bool.toNat_false,constantSum,Nat.mul_zero,
        Nat.zero_add]
      unfold total at *
      simpa [h] using ih
    | true =>
      simp only [wedges,h,Bool.true_and]
      unfold total at *
      simp only [List.map_cons,List.sum_cons,h,Bool.toNat_true,
        Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega

theorem sumEven (L : List α) (f : α → Nat)
    (h : ∀ a ∈ L, f a % 2 = 0) : total L f % 2 = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have t := ih (fun i hi => h i (by simp [hi]))
    have u := h a (by simp)
    change (f a + total L f) % 2 = 0
    omega

namespace Graph
variable (G : Graph α) [DecidableEq α]

theorem evenWedges (flat : G.Flat) (L : List α) (nd : L.Nodup) :
    total G.V (fun z => wedges (G.adj z) L) % 2 = 0 := by
  induction L with
  | nil => simp [wedges,constantSum]
  | cons a L ih =>
    obtain ⟨nm,nu⟩ := List.nodup_cons.mp nd
    have e := ih nu
    have s : total G.V (fun z => total L
        (fun y => (G.adj z a && G.adj z y).toNat)) % 2 = 0 := by
      rw [swapTotal G.V L (fun z y => (G.adj z a && G.adj z y).toNat)]
      apply sumEven
      intro y hy
      have ne : a ≠ y := by intro eq; subst y; contradiction
      have eq : (fun z => (G.adj z a && G.adj z y).toNat) =
          (fun z => (G.adj a z && G.adj y z).toNat) := by
        funext z; rw [G.sym z a,G.sym z y]
      rw [eq]
      exact flat.1 a y ne
    simp only [wedges,total_add]
    omega

theorem degreeFour (flat : G.Flat) (conn : G.Connected)
    (odd : G.V.length % 2 = 1) (x : α) : G.deg x % 4 = 0 := by
  have hh := evenMatrix G.V (fun i j => (G.adj i j).toNat)
    (by intro i j; exact congrArg Bool.toNat (G.sym i j)) (by intro i; simp [G.loopless])
  have dc : (fun i => total G.V (fun j => (G.adj i j).toNat)) =
      (fun _ : α => G.deg x) := by
    funext i; rw [← G.degTotal, G.regular flat conn i x]
  rw [dc,constantSum,Nat.mul_mod,odd] at hh
  have e : G.deg x % 2 = 0 := by simpa using hh
  have hw (i : α) : 2 * wedges (G.adj i) G.V + G.deg x = G.deg x * G.deg x := by
    have t := twiceWedges (G.adj i) G.V
    dsimp only at t
    rw [← G.degTotal, G.regular flat conn i x] at t
    exact t
  have wc : (fun i => wedges (G.adj i) G.V) =
      (fun _ : α => wedges (G.adj x) G.V) := by
    funext i
    have hi := hw i
    have hx := hw x
    omega
  have ew := G.evenWedges flat G.V G.unique
  rw [wc,constantSum,Nat.mul_mod,odd] at ew
  have we : wedges (G.adj x) G.V % 2 = 0 := by simpa using ew
  have sq : G.deg x * G.deg x % 4 = 0 := by
    rw [Nat.mul_mod]
    have h : G.deg x % 4 = 0 ∨ G.deg x % 4 = 2 := by omega
    rcases h with h | h <;> rw [h] <;> rfl
  have := hw x
  omega

#print axioms degreeFour


end Graph

theorem sizeEstimates (L : List (List α)) (a : Nat)
    (bounds : ∀ b ∈ L, b.length % 2 = 1 ∧ a ≤ b.length) :
    L.flatten.length % 2 = L.length % 2 ∧ a * L.length ≤ L.flatten.length := by
  induction L with
  | nil => simp
  | cons b L ih =>
    obtain ⟨hb,ha⟩ := bounds b (by simp)
    obtain ⟨ho,hl⟩ := ih (fun c hc => bounds c (by simp [hc]))
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.mul_succ]
    omega

-- In a square active component, the row Gram identity is I + J.
-- Even column weights imply that the row count is odd.
theorem oddRows [DecidableEq α] (R : List α) (C : List β)
    (D : α → β → Bool) (x : α) (hx : x ∈ R) (nd : R.Nodup)
    (cols : ∀ j ∈ C, total R (fun y => (D y j).toNat) % 2 = 0)
    (gram : ∀ y ∈ R, ip C (D x) (D y) = (decide (x ≠ y)).toNat) :
    R.length % 2 = 1 := by
  let f := fun y => total C (fun j => (D x j && D y j).toNat)
  have he : total R f % 2 = 0 := by
    unfold f
    rw [swapTotal R C (fun y j => (D x j && D y j).toNat)]
    apply sumEven
    intro j hj
    cases t : D x j with
    | false => simp [constantSum]
    | true => simpa using cols j hj
  have h0 : f x % 2 = 0 := by simpa [f,ip] using gram x hx
  have oddPart : ∀ S : List α, (∀ y ∈ S, f y % 2 = 1) →
      total S f % 2 = S.length % 2 := by
    intro S
    induction S with
    | nil => intro _; rfl
    | cons b S ih =>
      intro h
      have hb := h b (by simp)
      have hs := ih (fun y hy => h y (by simp [hy]))
      change (f b + total S f) % 2 = (S.length + 1) % 2
      omega
  have ht := oddPart (R.filter (· != x)) (by
    intro y hy
    obtain ⟨m,n⟩ := List.mem_filter.mp hy
    have ne : x ≠ y := by intro e; subst y; simp at n
    simpa [ne,ip,f] using gram y m)
  rw [splitPoint R x nd hx f] at he
  have len := removeLength R x nd hx
  omega

namespace Graph
variable (G : Graph α)

def active (x : α) := G.V.filter (fun y => decide (G.triangleEdge x y = 1))

theorem activeLength (x : α) :
    (G.active x).length = total G.V (G.triangleEdge x) := by
  unfold active total
  generalize G.V = L
  induction L with
  | nil => rfl
  | cons y L ih =>
    have h : G.triangleEdge x y = 0 ∨ G.triangleEdge x y = 1 := by
      unfold triangleEdge
      cases (G.adj x y && decide (0 < G.codeg x y)) <;> simp
    rcases h with h | h <;> simp [h,ih,Nat.add_comm]



variable [DecidableEq α]

-- The relation is I + C Cᵀ on the neighbourhood. It is constant along
-- every shared column by the second flatness test with c = x.
def link (x a y : α) := decide (G.test x a x y = 1)
def block (x a : α) := (G.nbrs x).filter (G.link x a)

omit [DecidableEq α] in
theorem tripleIP (x a y : α) :
    G.triple y a x = total (G.nbrs x) (fun j => (G.adj a j && G.adj y j).toNat) := by
  rw [G.sumNbr x (fun j => G.adj a j && G.adj y j)]
  unfold triple
  have eq : (fun j => (G.adj y j && G.adj a j && G.adj x j).toNat) =
      (fun j => (G.adj x j && (G.adj a j && G.adj y j)).toNat) := by
    funext j
    rw [Bool.and_comm _ (G.adj x j),Bool.and_comm (G.adj y j)]
  rw [eq]

theorem testIP (x a y : α) (hy : G.adj x y) :
    G.test x a x y = ((decide (y = a)).toNat +
      ip (G.nbrs x) (G.adj a) (G.adj y)) % 2 := by
  have ne : y ≠ x := by intro e; subst y; simp [G.loopless] at hy
  simp [test,ne,G.loopless,ip,G.tripleIP]
  <;> omega

theorem selfLink (flat : G.Flat) (x a : α) (ha : G.adj x a) :
    a ∈ G.block x a := by
  have ne : x ≠ a := by intro e; subst a; simp [G.loopless] at ha
  have e := flat.1 x a ne
  have h : G.triple a a x = G.codeg x a := by
    rw [G.tripleIP]
    have eq := G.sumNbr x (G.adj a)
    simpa [codeg] using eq
  have b : G.test x a x a = 1 := by
    simp [test,Ne.symm ne,G.loopless,h]
    <;> omega
  exact List.mem_filter.mpr ⟨G.memNbr.mpr ha,by simp [link,b]⟩

theorem blockOdd (flat : G.Flat) (x a : α) (ha : G.adj x a) :
    (G.block x a).length % 2 = 1 := by
  apply oddRows (G.block x a) (G.nbrs x) G.adj a (G.selfLink flat x a ha)
    ((G.nbrUnique x).sublist List.filter_sublist)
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
  · intro y hy
    obtain ⟨m,l⟩ := List.mem_filter.mp hy
    have h : G.test x a x y = 1 := of_decide_eq_true l
    rw [G.testIP x a y (G.memNbr.mp m)] at h
    have b : ip (G.nbrs x) (G.adj a) (G.adj y) < 2 := Nat.mod_lt _ (by decide)
    by_cases same : a = y
    · subst y; simp at h ⊢; omega
    · simp [same, Ne.symm same] at h ⊢; omega

#print axioms blockOdd


end Graph

theorem positiveBit (L : List α) (f : α → Bool) :
    0 < total L (fun i => (f i).toNat) ↔ ∃ i ∈ L, f i = true := by
  induction L with
  | nil => simp [total]
  | cons a L ih =>
    unfold total at *
    cases h : f a <;> simp [h,ih] <;> omega

theorem splitFilter (L : List α) (p q : α → Bool) :
    (L.filter (fun i => p i && q i)).length +
    (L.filter (fun i => p i && !q i)).length = (L.filter p).length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases h : p a <;> cases g : q a <;> simp [h,g] <;> omega

namespace Graph
variable (G : Graph α) [DecidableEq α]

theorem shared {x a y : α}
    (hy : G.adj x y) (ne : a ≠ y) (l : G.link x a y) :
    ∃ j ∈ G.nbrs x, G.adj a j ∧ G.adj y j := by
  have t : G.test x a x y = 1 := of_decide_eq_true l
  rw [G.testIP x a y hy] at t
  simp [Ne.symm ne,ip] at t
  have p : 0 < total (G.nbrs x) (fun j => (G.adj a j && G.adj y j).toNat) := by omega
  simpa only [Bool.and_eq_true] using
    (positiveBit _ (fun j => G.adj a j && G.adj y j)).mp p

theorem sameColumn (flat : G.Flat) {x a y j b : α} (hb : G.adj x b)
    (ha : G.adj x a) (hy : G.adj x y) (hj : G.adj x j)
    (aj : G.adj a j) (yj : G.adj y j) : G.link x b a = G.link x b y := by
  have h := flat.2 x b j x a y hb (by rw [G.sym]; exact hj)
    ha (by rw [G.sym]; exact aj) hy (by rw [G.sym]; exact yj)
  simp [link,h]

-- A predicate is saturated if it cannot distinguish two rows of one column.
def ClosedRows (x : α) (p : α → Bool) : Prop :=
  ∀ a y j, G.adj x a → G.adj x y → G.adj x j →
    G.adj a j → G.adj y j → p a = p y

omit [DecidableEq α] in
theorem activeClosed (x : α) : G.ClosedRows x (fun y => decide (0 < G.codeg x y)) := by
  intro a y j _ _ hj aj yj
  have pa : 0 < G.codeg x a := (positiveBit G.V
    (fun z => G.adj x z && G.adj a z)).mpr ⟨j,G.complete j,by simp [hj,aj]⟩
  have py : 0 < G.codeg x y := (positiveBit G.V
    (fun z => G.adj x z && G.adj y z)).mpr ⟨j,G.complete j,by simp [hj,yj]⟩
  simp [pa,py]

theorem blockLarge (flat : G.Flat) {x a : α} (ha : G.adj x a)
    (activeA : 0 < G.codeg x a) : 1 < (G.block x a).length := by
  obtain ⟨j,_,hj⟩ := (positiveBit G.V
    (fun z => G.adj x z && G.adj a z)).mp activeA
  simp only [Bool.and_eq_true] at hj
  obtain ⟨xj,aj⟩ := hj
  have ne : x ≠ j := by intro e; subst j; simp [G.loopless] at xj
  have ja : G.adj j a := by rw [G.sym]; exact aj
  have e := splitPoint G.V a G.unique (G.complete a)
    (fun z => (G.adj x z && G.adj j z).toNat)
  have parity := flat.1 x j ne
  unfold codeg at parity
  simp only [ha,ja,Bool.and_self,Bool.toNat_true] at e
  have pos : 0 < total (G.V.filter (· != a))
      (fun z => (G.adj x z && G.adj j z).toNat) := by omega
  obtain ⟨y,mem,h⟩ := (positiveBit _ (fun z => G.adj x z && G.adj j z)).mp pos
  simp only [Bool.and_eq_true] at h
  obtain ⟨xy,jy⟩ := h
  have me := G.selfLink flat x a ha
  have ly := G.sameColumn flat ha ha xy xj aj (by rw [G.sym]; exact jy)
  have my : y ∈ G.block x a := List.mem_filter.mpr
    ⟨G.memNbr.mpr xy,ly.symm.trans (List.mem_filter.mp me).2⟩
  have nd : (G.block x a).Nodup := (G.nbrUnique x).sublist List.filter_sublist
  rw [removeLength _ a nd me]
  have hpos := List.length_pos_of_mem (List.mem_filter.mpr
    ⟨my,(List.mem_filter.mp mem).2⟩ : y ∈ (G.block x a).filter (· != a))
  omega


-- Exact cover expressed as multiplicity one on selected rows, zero elsewhere.
def Cover (x : α) (p : α → Bool) (L : List (List α)) : Prop :=
  (∀ R ∈ L, ∃ a ∈ G.nbrs x, 0 < G.codeg x a ∧ R = G.block x a) ∧
  (∀ y ∈ G.nbrs x, total L (fun R => (decide (y ∈ R)).toNat) = (p y).toNat) ∧
  L.flatten.length = ((G.nbrs x).filter p).length

theorem decompose (flat : G.Flat) (x : α) (n : Nat) (p : α → Bool)
    (bound : ((G.nbrs x).filter p).length ≤ n)
    (cl : G.ClosedRows x p)
    (ok : ∀ a ∈ G.nbrs x, p a → 0 < G.codeg x a) :
    ∃ L, G.Cover x p L := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    by_cases h : 0 < ((G.nbrs x).filter p).length
    case neg =>
      refine ⟨[], by simp, ?_, by simp; omega⟩
      intro y hy
      have py : p y = false := by
        cases e : p y with
        | false => rfl
        | true => exact False.elim (h (List.length_filter_pos_iff.mpr ⟨y,hy,e⟩))
      simp [py,total]
    case pos =>

      obtain ⟨a,ma,pa⟩ := List.length_filter_pos_iff.mp h
      have ha := G.memNbr.mp ma
      let q := fun i => p i && !G.link x a i
      have sub : ∀ y ∈ G.nbrs x, G.link x a y → p y := by
        intro y my ly
        by_cases e : a = y
        · subst y; exact pa
        have hy := G.memNbr.mp my
        obtain ⟨j,mj,aj,yj⟩ := G.shared hy e ly
        rw [← cl a y j ha hy (G.memNbr.mp mj) aj yj]
        exact pa
      have eq : (G.nbrs x).filter (fun i => p i && G.link x a i) = G.block x a := by
        apply List.filter_congr
        intro i hi
        cases e : G.link x a i with
        | false => simp
        | true => simp [sub i hi e]
      have len := splitFilter (G.nbrs x) p (G.link x a)
      rw [eq] at len
      have pos := List.length_pos_of_mem (G.selfLink flat x a ha)
      have qc : G.ClosedRows x q := by
        intro i y j xi xy xj ij yj
        unfold q
        rw [cl i y j xi xy xj ij yj, G.sameColumn flat ha xi xy xj ij yj]
      have qo : ∀ i ∈ G.nbrs x, q i → 0 < G.codeg x i := by
        intro i mi qi
        simp only [q,Bool.and_eq_true] at qi
        exact ok i mi qi.1
      obtain ⟨L,hL,cL,lL⟩ := ih ((G.nbrs x).filter q).length (by unfold q; omega) q (Nat.le_refl _) qc qo
      refine ⟨G.block x a :: L, ?_, ?_, ?_⟩
      · intro R hr
        rcases List.mem_cons.mp hr with e | e
        · exact ⟨a,ma,ok a ma pa,e⟩
        · exact hL R e
      · intro y my
        change (decide (y ∈ G.block x a)).toNat +
          total L (fun R => (decide (y ∈ R)).toNat) = _
        rw [cL y my]
        cases e : G.link x a y with
        | false => simp [block,q,my,e]
        | true => simp [block,q,my,e,sub y my e]
      · rw [List.flatten_cons,List.length_append,lL]
        exact len

theorem blockSelection (flat : G.Flat) (odd : G.V.length % 2 = 1) :
    ∃ x L, G.Cover x (fun y => decide (0 < G.codeg x y)) L ∧
      L.length % 2 = 0 ∧ (∀ R ∈ L, R.length % 2 = 1 ∧ 3 ≤ R.length) ∧
      L.flatten.length = total G.V (G.triangleEdge x) := by
  obtain ⟨t,mt,even⟩ := selectVertex (G.V.map (fun x => total G.V (G.triangleEdge x)))
    (by simpa using odd) G.triangleHandshake
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp mt
  obtain ⟨L,hL⟩ := G.decompose flat x _ _ (Nat.le_refl _) (G.activeClosed x)
    (fun _ _ h => of_decide_eq_true h)
  have sizes : ∀ R ∈ L, R.length % 2 = 1 ∧ 3 ≤ R.length := by
    intro R hr
    obtain ⟨a,ma,pa,rfl⟩ := hL.1 R hr
    have e := G.blockOdd flat x a (G.memNbr.mp ma)
    have b := G.blockLarge flat (G.memNbr.mp ma) pa
    omega
  have len : L.flatten.length = total G.V (G.triangleEdge x) := by
    rw [hL.2.2,← G.activeLength]
    unfold active nbrs
    rw [List.filter_filter]
    apply congrArg List.length
    apply List.filter_congr
    intro y _
    unfold triangleEdge
    cases G.adj x y <;> cases decide (0 < G.codeg x y) <;> rfl
  have par := (sizeEstimates L 3 sizes).1
  exact ⟨x,L,hL,by omega,sizes,len⟩

#print axioms blockSelection


-- The remaining inputs of Sections 1, 4, 5 and 6. Here t is the
-- actual sum of the active block sizes and q is their count.
structure Remaining (n r k t q : Nat) (sizes : List Nat) where
  d : Nat
  m : Nat
  a : Nat
  least : (∀ s ∈ sizes, a ≤ s) ∧ (0 < q → a ∈ sizes)
  atLeastFour : 4 ≤ q + (r-t)
  lowerRank : r + (q + (r-t)) ≤ k + 2
  distance : 1 + r + d ≤ n
  cut : d ≤ 2*r → q ≥ 3
  three : 0 < q → a = 3 → m + 3*r ≤ d + 9
  five : 0 < q → a = 5 → m + 3*r ≤ d + 13
  missing : q ≥ 2 → Missing (q + (r-t)) m
  four : q + (r-t) = 4 → q = 2 → Four a (t-a) d
  six : ∀ h : q ≥ 2, r = 16 → q + (r-t) = 6 → q = 2 → a = 5 → t-a = 7 →
    Six m (missing h).s

theorem reduction63 (flat : G.Flat) (conn : G.Connected)
    (odd : G.V.length % 2 = 1) (base : α)
    (degree : 16 ≤ G.deg base) (k : Nat)
    (squareZeroRank : 2*k ≤ G.V.length)
    (maximal : G.V.length = 61 → 2*k+1 = 61 → Nonempty (CosetData 61))
    (data : ∀ x L, G.Cover x (fun y => decide (0 < G.codeg x y)) L →
       Nonempty (Remaining G.V.length (G.deg x) k L.flatten.length
          L.length (L.map List.length))) : 63 ≤ G.V.length := by
  by_cases small : G.V.length ≤ 61
  · have rank : k ≤ 29 := by
      by_cases eq : G.V.length = 61
      · exact rankAt61 k (by omega) (maximal eq)
      · omega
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
        have := w.lowerRank
        omega
      · omega
    have least := w.least.2 nz
    obtain ⟨R,hR,eq⟩ := List.mem_map.mp least
    have ha := sizes R hR
    have loc : Local G.V.length (G.deg x) k L.flatten.length := {
      p := L.length + (G.deg x - L.flatten.length)
      q := L.length
      a := w.a
      d := w.d
      m := w.m
      blocks := ⟨w.atLeastFour,by omega,by omega⟩
      lowerRank := w.lowerRank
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

#print axioms reduction63
end Graph
end PC90318

