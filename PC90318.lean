import Std

/- PC-90318. Conditional reduction of the 63 bound.
   No import of Mathlib or of the prior graph formalization.
   All inputs not proved here are explicit in the types below. -/
namespace PC90318

-- The degrees in the subgraph supported on triangle edges.
theorem selectVertex (xs : List Nat) (odd : xs.length % 2 = 1)
    (handshake : xs.sum % 2 = 0) : ∃ t ∈ xs, t % 2 = 0 := by
  suffices h : (∀ t ∈ xs, t % 2 ≠ 0) → xs.sum % 2 = xs.length % 2 by
    apply Classical.byContradiction
    intro hn
    have eq := h (fun t ht he => hn ⟨t, ht, he⟩)
    omega
  clear odd handshake
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro h
    have ha := h a (by simp)
    have ht := ih (fun t ht => h t (by simp [ht]))
    rw [List.sum_cons, List.length_cons]
    omega

-- Parity of a binary dot product. Rows of a matrix are lists of Bool.
def dot : List Bool → List Bool → Bool
  | x :: xs, y :: ys => (x && y) ^^ dot xs ys
  | _, _ => false

def prod : List Bool → List Bool → List Bool
  | x :: xs, y :: ys => (x && y) :: prod xs ys
  | _, _ => []

def neither : List Bool → List Bool → List Bool
  | x :: xs, y :: ys => (!x && !y) :: neither xs ys
  | _, _ => []

theorem expand (x y z : List Bool) (xy : x.length = y.length)
    (xz : x.length = z.length) :
    dot (neither x y) z =
    (z.foldr (· ^^ ·) false ^^ dot x z ^^ dot y z ^^ dot (prod x y) z) := by
  induction x generalizing y z with
  | nil =>
    cases y <;> cases z <;> simp_all [neither, dot, prod]
  | cons a x ih =>
    cases y with
    | nil => simp at xy
    | cons b y =>
      cases z with
      | nil => simp at xz
      | cons c z =>
        simp only [List.length_cons, Nat.succ.injEq] at xy xz
        simp only [neither, dot, prod, List.foldr_cons, ih y z xy xz]
        generalize z.foldr (· ^^ ·) false = u
        generalize dot x z = v
        generalize dot y z = w
        generalize dot (prod x y) z = q
        cases a <;> cases b <;> cases c <;> cases u <;> cases v <;>
          cases w <;> cases q <;> rfl

-- x and z are rows of the same block, y is on the other side.
theorem mixedOrthogonal (x y z : List Bool)
    (xy : x.length = y.length) (xz : x.length = z.length)
    (odd : z.foldr (· ^^ ·) false = true) (cross : dot y z = true)
    (triple : dot (prod x y) z = dot x z) :
    dot (neither x y) z = false := by
  rw [expand x y z xy xz, odd, cross, triple]
  cases dot x z <;> rfl

-- Independent first factors remain independent after tensoring each
-- with its own nonzero second factor, over F2.
def lin {I J : Type} (L : List I) (c : I → Bool) (u : I → J → Bool) (j : J) :=
  L.foldr (fun i s => (c i && u i j) ^^ s) false

def Indep {I J : Type} (L : List I) (u : I → J → Bool) :=
  ∀ c : I → Bool, (∀ j, lin L c u j = false) → ∀ i ∈ L, c i = false

theorem tensorIndep {I J K : Type} (L : List I) (u : I → J → Bool)
    (v : I → K → Bool) (hu : Indep L u) (hv : ∀ i ∈ L, ∃ k, v i k = true) :
    Indep L (fun i (p : J × K) => u i p.1 && v i p.2) := by
  intro c hc i hi
  obtain ⟨k, hk⟩ := hv i hi
  have h : ∀ j, lin L (fun l => c l && v l k) u j = false := by
    intro j
    rw [← hc (j,k)]
    unfold lin
    have eq : (fun l s => (c l && v l k && u l j) ^^ s) =
        (fun l s => (c l && (u l j && v l k)) ^^ s) := by
      funext l s
      cases c l <;> cases v l k <;> cases u l j <;> rfl
    exact congrArg (fun f => L.foldr f false) eq
  have r := hu _ h i hi
  simpa [hk] using r

-- The rank-product step, abstracting the dimension facts only.
structure Missing (p m : Nat) where
  gram : Nat
  rankM : Nat
  s : Nat
  terms : Nat
  gramEq : gram + 2 = p
  -- Express the all-ones vector in a basis of projected columns.
  termsOdd : terms % 2 = 1
  proper : terms ≠ 1
  basisSize : terms ≤ s
  restrict : gram + s ≤ rankM + 1
  sylvester : 2 * rankM ≤ gram + m

theorem missingBound {p m} (x : Missing p m) :
    3 ≤ x.s ∧ p + 2 * x.s ≤ m + 4 ∧ p + 2 ≤ m := by
  cases x
  simp only
  omega

-- Counts in the six footprints of sizes a,b,1,1.
structure Four (a b d : Nat) where
  ab : Nat
  au : Nat
  av : Nat
  bu : Nat
  bv : Nat
  uv : Nat
  total : d = ab + au + av + bu + bv + uv
  first : a ≤ au ∧ a ≤ av
  second : b ≤ bu ∧ b ≤ bv
  pair : 1 ≤ uv
  stacked : Nat
  products : Nat
  stackedDim : stacked + 1 = a + b
  tensorDim : a ≤ products + 1 ∧ b ≤ products + 1
  orthogonalDim : stacked + products ≤ ab

theorem fourBound {a b d} (x : Four a b d) :
    3 * (a + b) + max a b ≤ d + 1 := by
  cases x
  omega

-- e is the distinguished singleton, T consists of the other three.
-- When a support through e and A also meets T, a pure column
-- through one of these extra labels exists by the pure XOR identity.
structure Extra (t b : Nat) : Prop where
  size : t ≤ 3
  meetsB : b ≤ 1
  footprint : (2 + t + b) % 2 = 0
  pure : 0 < t → ∃ k i : Nat,
    (k = 2 ∨ k = 4) ∧
    -- A pure pair lies either inside T (forbidden) or through e.
    (k = 2 → (2 % 2 = 1 ∨ i = 2)) ∧
    (k = 4 → i = 1 + t) ∧ i % 2 = 1
  -- When B is absent, intersection with the T-column is exactly t.
  triple : b = 0 → t = 0 ∨ t % 2 = 1

theorem onlySingleton {t b} (x : Extra t b) : t = 0 ∧ b = 0 := by
  cases x with
  | mk size meetsB footprint pure triple =>
    by_cases h : 0 < t
    · obtain ⟨k,i,hk,hp,hf,ho⟩ := pure h
      omega
    · omega

structure Distinguished (m : Nat) where
  through : List (Nat × Nat)
  missed : Nat
  total : through.length + missed = 15
  missedBound : missed ≤ m
  intersections : ∀ z ∈ through, Extra z.1 z.2
  -- Orthonormal family in the five coordinates of A.
  dimension : (∀ z ∈ through, z.1 = 0 ∧ z.2 = 0) → through.length ≤ 5

structure Six (m s : Nat) where
  groups : s = 3 → ∃ x y z : Nat,
    0 < x ∧ 0 < y ∧ 0 < z ∧ x % 2 = 0 ∧ y % 2 = 0 ∧ z % 2 = 0 ∧
    x + y + z ≤ m ∧
    ((x = 2 ∨ y = 2 ∨ z = 2) → ∃ u v : Nat,
      u % 2 = 1 ∧ v % 2 = 1 ∧ u + v = 4 ∧
      ((u = 1 ∨ v = 1) → Nonempty (Distinguished m)))

theorem sixExcluded {m} (x : Missing 6 m) (small : m ≤ 9)
    (data : Six m x.s) : False := by
  obtain ⟨lo, hi, _⟩ := missingBound x
  obtain ⟨a,b,c,ha,hb,hc,ea,eb,ec,tot,h⟩ := data.groups (by omega)
  obtain ⟨u,v,ou,ov,sum,pick⟩ := h (by omega)
  obtain ⟨w⟩ := pick (by omega)
  have bound := w.dimension (fun z hz => onlySingleton (w.intersections z hz))
  have := w.total
  have := w.missedBound
  omega

-- A numerical interface to the block decomposition at a vertex.
-- q counts nonsingleton blocks, a is their minimum size.
structure Local (n r rankG t : Nat) where
  p : Nat
  q : Nat
  a : Nat
  d : Nat
  m : Nat
  blocks : 4 ≤ p ∧ p % 2 = 0 ∧ q ≤ p
  lowerRank : r + p ≤ rankG + 2
  distance : 1 + r + d ≤ n
  parity : t % 2 = q % 2
  sizes : t + p = r + q
  minimumSize : q > 0 → 3 ≤ a ∧ a % 2 = 1
  minSum : q ≥ 2 → 2 * a ≤ t
  fourSum : q ≥ 4 → 4 * a ≤ t
  noLarge : q = 0 → t = 0
  cut : d ≤ 2 * r → q ≥ 3
  three : a = 3 → m + 3 * r ≤ d + 9
  five : a = 5 → m + 3 * r ≤ d + 13
  missing : q ≥ 2 → Missing p m
  four : p = 4 → q = 2 → Four a (t-a) d
  six : ∀ h : q ≥ 2, r = 16 → p = 6 → q = 2 → a = 5 → t-a = 7 →
    Six m (missing h).s

theorem localExclusion {n r rankG t} (x : Local n r rankG t)
    (degree : 16 ≤ r) (multiple : r % 4 = 0)
    (small : n ≤ 61) (rankBound : rankG ≤ 29) (even : t % 2 = 0) : False := by
  obtain ⟨p,q,a,d,m,blocks,lr,dist,par,sizes,mn,two,four,zero,cut,
    th,fi,miss,fourData,sixData⟩ := x
  have r16 : r = 16 := by
    by_cases large : r ≥ 20
    · have hq := cut (by omega)
      have ht := four (by omega)
      have ha := mn (by omega)
      omega
    · omega
  have hq : q ≥ 2 := by omega
  have ha := mn (by omega)
  have ht := two hq
  have mb := missingBound (miss hq)
  have a5 : 5 ≤ a := by omega
  have q2 : q = 2 := by omega
  by_cases hp : p = 4
  · have hb := fourBound (fourData hp q2)
    omega
  · have p6 : p = 6 := by omega
    subst p
    exact sixExcluded (miss hq) (by omega)
      (sixData hq r16 rfl q2 (by omega) (by omega))

theorem conditional63 (n r rankG : Nat) (degrees : List Nat)
    (order : degrees.length = n) (odd : n % 2 = 1)
    (handshake : degrees.sum % 2 = 0)
    (degree : 16 ≤ r) (multiple : r % 4 = 0)
    (squareZeroRank : 2 * rankG ≤ n)
    (codeBound : n % 8 = 5 → 2 * rankG + 3 ≤ n)
    (profiles : ∀ t ∈ degrees, Nonempty (Local n r rankG t)) : 63 ≤ n := by
  obtain ⟨t,mem,even⟩ := selectVertex degrees (by omega) handshake
  obtain ⟨x⟩ := profiles t mem
  by_cases small : n ≤ 61
  · exact False.elim (localExclusion x degree multiple small (by omega) even)
  · omega

#print axioms selectVertex
#print axioms mixedOrthogonal
#print axioms tensorIndep
#print axioms missingBound
#print axioms fourBound
#print axioms sixExcluded
#print axioms conditional63
end PC90318


namespace PC90318

-- Sum over a finite vertex enumeration. A symmetric matrix with zero
-- diagonal has even total weight, by removing the first row and column.
def total {α : Type} (V : List α) (f : α → Nat) := (V.map f).sum

theorem total_add {α : Type} (V : List α) (f g : α → Nat) :
    total V (fun i => f i + g i) = total V f + total V g := by
  induction V with
  | nil => rfl
  | cons a V ih =>
    unfold total at *
    simp only [List.map_cons, List.sum_cons]
    omega

theorem evenMatrix {α : Type} (V : List α) (w : α → α → Nat)
    (sym : ∀ i j, w i j = w j i) (diag : ∀ i, w i i = 0) :
    total V (fun i => total V (w i)) % 2 = 0 := by
  induction V with
  | nil => rfl
  | cons a V ih =>
    have step : ∀ f : α → Nat, total (a::V) f = f a + total V f := by
      intro f; rfl
    rw [step, step, diag]
    have eq : (fun i => total (a::V) (w i)) =
        (fun i => w a i + total V (w i)) := by
      funext i
      rw [step, sym i a]
    rw [eq, total_add]
    omega

structure Graph (α : Type) where
  V : List α
  unique : V.Nodup
  complete : ∀ x, x ∈ V
  adj : α → α → Bool
  sym : ∀ i j, adj i j = adj j i
  loopless : ∀ i, adj i i = false

namespace Graph
variable {α : Type} (G : Graph α)

def codeg (x b : α) := total G.V (fun z => (G.adj x z && G.adj b z).toNat)
def triple (v y c : α) :=
  total G.V (fun z => (G.adj v z && G.adj y z && G.adj c z).toNat)

def test [DecidableEq α] (x y c v : α) :=
  ((decide (v = y)).toNat + (1 + (decide (v = c)).toNat) *
    (G.triple v y c + (G.adj x c).toNat)) % 2

def Flat [DecidableEq α] : Prop :=
  (∀ x b, x ≠ b → G.codeg x b % 2 = 0) ∧
  (∀ x y b c v w, G.adj x y → G.adj b c →
    G.adj x v → G.adj b v → G.adj x w → G.adj b w →
    G.test x y c v = G.test x y c w)

def triangleEdge (x y : α) :=
  (G.adj x y && decide (0 < G.codeg x y)).toNat

theorem triangleHandshake :
    total G.V (fun i => total G.V (G.triangleEdge i)) % 2 = 0 := by
  apply evenMatrix
  · intro i j
    have hc : G.codeg i j = G.codeg j i := by
      unfold codeg
      have e : (fun z => (G.adj i z && G.adj j z).toNat) =
          (fun z => (G.adj j z && G.adj i z).toNat) := by
        funext z; rw [Bool.and_comm]
      rw [e]
    unfold triangleEdge
    rw [G.sym i j, hc]
  · intro i
    simp [triangleEdge, G.loopless]

-- Odd triple count for three different neighbours, directly from the tests.
theorem oddTriple [DecidableEq α] (flat : G.Flat) (x y c v : α)
    (hy : G.adj x y) (hc : G.adj x c) (hv : G.adj x v)
    (yc : y ≠ c) (vy : v ≠ y) (vc : v ≠ c) :
    G.triple v y c % 2 = 1 := by
  have he := flat.2 x y x c v y hy hc hv hv hy hy
  have ht : G.triple y y c = G.codeg y c := by simp [triple, codeg]
  have hp := flat.1 y c yc
  simp [test, vy, vc, yc, ht, hc] at he
  omega

theorem graphReduction (r rankG : Nat) (odd : G.V.length % 2 = 1)
    (degree : 16 ≤ r) (multiple : r % 4 = 0)
    (squareZeroRank : 2 * rankG ≤ G.V.length)
    (codeBound : G.V.length % 8 = 5 → 2 * rankG + 3 ≤ G.V.length)
    (profiles : ∀ x, Nonempty (Local G.V.length r rankG
      (total G.V (G.triangleEdge x)))) : 63 ≤ G.V.length := by
  apply conditional63 G.V.length r rankG
    (G.V.map (fun x => total G.V (G.triangleEdge x)))
    (by simp) odd G.triangleHandshake degree multiple squareZeroRank codeBound
  intro t ht
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ht
  exact profiles x

#print axioms triangleHandshake
#print axioms oddTriple
#print axioms graphReduction
end Graph
end PC90318

namespace PC90318

-- Real and imaginary parts of (1+i)^n over exact integers.
def gauss : Nat → Int × Int
  | 0 => (1, 0)
  | n+1 => let z := gauss n; (z.1 - z.2, z.1 + z.2)

theorem at61 : (gauss 61).1 = -1073741824 := by decide +kernel

-- One coset, represented by the list of signs of its elements.
-- A permutation reversing all signs forces its sum to vanish.
theorem cancelSigns (s : List Int) (rev : s.Perm (s.map Neg.neg)) :
    s.sum = 0 := by
  have negsum : (s.map Neg.neg).sum = -s.sum := by
    clear rev
    induction s with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, List.sum_cons, ih]
      omega
  have preserve : ∀ a b : List Int, a.Perm b → a.sum = b.sum := by
    intro a b hp
    induction hp with
    | nil => rfl
    | cons _ _ ih => simp only [List.sum_cons, ih]
    | swap => simp only [List.sum_cons]; omega
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have he := preserve _ _ rev
  omega

structure CosetData (n : Nat) where
  codeSize : Nat
  positive : 0 < codeSize
  others : List (List Int)
  pairOff : ∀ s ∈ others, s.Perm (s.map Neg.neg)
  partitionSum : (gauss n).1 = (codeSize : Int) + (others.map List.sum).sum

theorem positiveGauss {n} (data : CosetData n) : 0 < (gauss n).1 := by
  have h : ∀ l : List (List Int), (∀ s ∈ l, s.Perm (s.map Neg.neg)) →
      (l.map List.sum).sum = 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro hp
      rw [List.map_cons, List.sum_cons, cancelSigns a (hp a (by simp)),
          ih (fun s hs => hp s (by simp [hs]))]
      rfl
  rw [data.partitionSum, h _ data.pairOff]
  have := data.positive
  omega

theorem rankAt61 (k : Nat) (sq : 2*k ≤ 61)
    (maximal : 2*k+1 = 61 → Nonempty (CosetData 61)) : k ≤ 29 := by
  by_cases eq : 2*k+1 = 61
  · obtain ⟨data⟩ := maximal eq
    have pos := positiveGauss data
    rw [at61] at pos
    omega
  · omega

-- Final interface. Only the extremal rank at order 61 requires coset data.
theorem boundViaCosets {α : Type} (G : Graph α) (r k : Nat)
    (odd : G.V.length % 2 = 1) (degree : 16 ≤ r) (multiple : r % 4 = 0)
    (squareZeroRank : 2*k ≤ G.V.length)
    (maximal : G.V.length = 61 → 2*k+1 = 61 → Nonempty (CosetData 61))
    (profiles : ∀ x, Nonempty (Local G.V.length r k
      (total G.V (G.triangleEdge x)))) : 63 ≤ G.V.length := by
  by_cases small : G.V.length ≤ 61
  · have rank : k ≤ 29 := by
      by_cases eq : G.V.length = 61
      · exact rankAt61 k (by omega) (maximal eq)
      · omega
    obtain ⟨t, ht, even⟩ := selectVertex
      (G.V.map (fun x => total G.V (G.triangleEdge x)))
      (by simpa using odd) G.triangleHandshake
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ht
    obtain ⟨profile⟩ := profiles x
    exact False.elim (localExclusion profile degree multiple small rank even)
  · omega

#print axioms at61
#print axioms cancelSigns
#print axioms boundViaCosets
end PC90318

