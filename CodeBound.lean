import GraphSteps

/- A direct bound on any collection of binary vectors of length at most 61
   whose pairwise distances are multiples of four. No coset assumptions. -/
namespace PC90318.Walsh
variable {α β : Type}

def wt (V : List α) (d : α → Bool) := total V (fun i => (d i).toNat)

def tr : List α → (α → Bool) → Nat → Int
  | [], _, s => if s % 4 = 0 then 4 else 0
  | i :: V, d, s => tr V d s + (if d i then -(tr V d (s+1)) else tr V d (s+1))

theorem cycle (V : List α) (d : α → Bool) (s : Nat) :
    tr V d (s+4) = tr V d s := by
  induction V generalizing s with
  | nil => simp [tr]
  | cons i V ih =>
    rw [tr,tr,ih s,show s+4+1 = s+1+4 by omega,ih (s+1)]

def mass (V : List α) (d : α → Bool) :=
  tr V d 0 + tr V d 1 + tr V d 2 + tr V d 3
def alt (V : List α) (d : α → Bool) :=
  tr V d 0 - tr V d 1 + tr V d 2 - tr V d 3

theorem extremes (V : List α) (d : α → Bool) :
    mass V d = (if wt V d = 0 then 4 * (2:Int)^V.length else 0) ∧
    alt V d = (if wt V d = V.length then 4 * (2:Int)^V.length else 0) := by
  induction V with
  | nil => exact ⟨rfl,rfl⟩
  | cons i V ih =>
    have b : wt V d ≤ V.length := by
      clear ih
      induction V with
      | nil => exact Nat.le_refl _
      | cons a V h =>
        change (d a).toNat + wt V d ≤ V.length + 1
        cases d a <;> simp <;> omega
    have e : wt (i::V) d = (d i).toNat + wt V d := rfl
    have c := cycle V d 0
    simp only [Nat.zero_add] at c
    simp only [mass,alt,tr,List.length_cons,Int.pow_succ,e,Nat.reduceAdd] at *
    cases h : d i
    · have ne : wt V d ≠ V.length + 1 := by omega
      simp only [Bool.toNat_false,Nat.zero_add, Bool.false_eq_true,if_false,if_neg ne]
      by_cases z : wt V d = 0 <;> simp [z] at * <;> omega
    · have ne : 1 + wt V d ≠ 0 := by omega
      have ee : (1 + wt V d = V.length + 1) ↔ wt V d = V.length := by omega
      simp only [if_true,Bool.toNat_true, if_neg ne,ee]
      by_cases l : wt V d = V.length <;> simp [l] at * <;> omega

-- Real and imaginary differences rotate backwards once per nonzero bit.
def rot (s : Nat) (a b : Int) : Int × Int :=
  match s % 4 with
  | 0 => (a,b)
  | 1 => (b,-a)
  | 2 => (-a,-b)
  | _ => (-b,a)

theorem rot0 (s : Nat) (a b : Int) :
    rot s (a-b) (a+b) = ((rot s a b).1 - (rot s a b).2,
                          (rot s a b).1 + (rot s a b).2) := by
  unfold rot; split <;> simp only [Prod.mk.injEq] <;> omega

theorem rot1 (s : Nat) (a b : Int) :
    rot (1+s) (a-b) (a+b) = ((rot s a b).1 + (rot s a b).2,
                          (rot s a b).2 - (rot s a b).1) := by
  have h : s%4 = 0 ∨ s%4 = 1 ∨ s%4 = 2 ∨ s%4 = 3 := by omega
  unfold rot
  rcases h with h|h|h|h <;>
    rw [show (1+s)%4 = (1+s%4)%4 by omega] <;> rw [h] <;> simp <;> omega

theorem phase (V : List α) (d : α → Bool) :
    (tr V d 0 - tr V d 2, tr V d 3 - tr V d 1) =
    rot (wt V d) (4*(gauss V.length).1) (4*(gauss V.length).2) := by
  induction V with
  | nil => rfl
  | cons i V ih =>
    have e : wt (i::V) d = (d i).toNat + wt V d := rfl
    have c := cycle V d 0
    simp only [Nat.zero_add] at c
    simp only [tr,List.length_cons,gauss,Int.mul_sub,Int.mul_add,e,Nat.reduceAdd]
    cases h : d i
    · simp only [Bool.toNat_false,Nat.zero_add,Bool.false_eq_true,if_false]
      rw [rot0,← ih]
      simp only [Prod.mk.injEq]; omega
    · simp only [Bool.toNat_true,if_true]
      rw [rot1,← ih]
      simp only [Prod.mk.injEq]; omega




theorem eval61 (V : List α) (d : α → Bool)
    (len : V.length = 61) (div : wt V d % 4 = 0) :
    tr V d 0 = (if wt V d = 0 then (2:Int)^61 else 0) - 2147483648 := by
  obtain ⟨a,b⟩ := extremes V d
  have p := congrArg Prod.fst (phase V d)
  have ne : wt V d ≠ V.length := by omega
  rw [if_neg ne] at b
  simp only [len,at61,rot,div] at p
  unfold mass at a
  unfold alt at b
  rw [len] at a
  by_cases z : wt V d = 0 <;> simp [z] at a ⊢ <;> omega

def S (L : List β) (f : β → Int) := (L.map f).sum

theorem Sadd (L : List β) (f g : β → Int) :
    S L (fun x => f x + g x) = S L f + S L g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    unfold S at *
    simp only [List.map_cons,List.sum_cons]
    omega

theorem Sscale (L : List β) (f : β → Int) (a : Int) :
    S L (fun x => a * f x) = a * S L f := by
  induction L with
  | nil => simp [S]
  | cons b L ih =>
    unfold S at *
    simp [Int.mul_add,ih]

theorem Sconst (L : List β) (a : Int) : S L (fun _ => a) = (L.length : Int)*a := by
  induction L with
  | nil => simp [S]
  | cons b L ih =>
    unfold S at *
    simp [ih,Int.add_mul,Int.add_comm]

def energy (L : List β) (u : β → α → Bool) (V : List α) (s : Nat) (w : β → Int) :=
  S L (fun x => S L (fun y => (w x * w y) * tr V (fun i => u x i ^^ u y i) s))

def flip (u : β → α → Bool) (i : α) (w : β → Int) :=
  fun x => if u x i then -(w x) else w x

theorem step (L : List β) (u : β → α → Bool) (V : List α) (s : Nat) (w : β → Int)
    (i : α) :
    energy L u (i::V) s w = energy L u V s w + energy L u V (s+1) (flip u i w) := by
  unfold energy
  rw [← Sadd]
  apply congrArg (S L)
  funext x
  rw [← Sadd]
  apply congrArg (S L)
  funext y
  rw [tr,Int.mul_add]
  unfold flip
  cases u x i <;> cases u y i <;> simp [Int.mul_neg,Int.neg_mul]

theorem baseEnergy (L : List β) (u : β → α → Bool) (s : Nat) (w : β → Int) :
    energy L u [] s w = S L w * (if s % 4 = 0 then 4 else 0) * S L w := by
  let c : Int := if s % 4 = 0 then 4 else 0
  have e : ∀ a b : Int, a*b*c = c*(a*b) := fun a b => Int.mul_comm _ _
  change S L (fun x => S L (fun y => w x * w y * c)) = S L w * c * S L w
  simp only [e,Sscale]
  rw [Int.mul_comm (S L w) c,Int.mul_assoc]
  congr 1
  rw [← Sscale]
  apply congrArg (S L)
  funext i
  exact Int.mul_comm _ _

theorem positive (L : List β) (u : β → α → Bool) (V : List α) (s : Nat) (w : β → Int) :
    0 ≤ energy L u V s w ∧
    (s = 0 → S L w > 0 → 0 < energy L u V s w) := by
  induction V generalizing s w with
  | nil =>
    rw [baseEnergy]
    constructor
    · split
      · by_cases h : 0 ≤ S L w
        · exact Int.mul_nonneg (Int.mul_nonneg h (by decide)) h
        · have e := Int.mul_nonneg (Int.neg_nonneg_of_nonpos (show S L w ≤ 0 by omega))
            (Int.neg_nonneg_of_nonpos (show S L w ≤ 0 by omega))
          rw [Int.neg_mul_neg] at e
          rw [Int.mul_comm (S L w) 4,Int.mul_assoc]
          exact Int.mul_nonneg (by decide) e
      · simp
    · intro h hw
      subst s
      exact Int.mul_pos (Int.mul_pos hw (by decide)) hw
  | cons i V ih =>
    rw [step]
    obtain ⟨p,q⟩ := ih s w
    have r := (ih (s+1) (flip u i w)).1
    constructor
    · omega
    · intro h hw
      have := q h hw
      omega


theorem Scongr {L : List β} {f g : β → Int}
    (h : ∀ i ∈ L, f i = g i) : S L f = S L g := by
  unfold S; rw [List.map_congr_left h]

theorem single [DecidableEq β] (L : List β) (nd : L.Nodup) (x : β) (c : Int) :
    S L (fun y => if x = y then c else 0) = if x ∈ L then c else 0 := by
  induction L with
  | nil => simp [S]
  | cons a L ih =>
    obtain ⟨na,nl⟩ := List.nodup_cons.mp nd
    have e := ih nl
    unfold S at *
    rw [List.map_cons,List.sum_cons,e]
    by_cases h : x = a
    · subst a; simp [na]
    · simp [h]

theorem length61 (L : List β) (nd : L.Nodup) (u : β → α → Bool)
    (V : List α) (len : V.length = 61)
    (sep : ∀ x ∈ L, ∀ y ∈ L, wt V (fun i => u x i ^^ u y i) = 0 ↔ x = y)
    (div : ∀ x ∈ L, ∀ y ∈ L, wt V (fun i => u x i ^^ u y i) % 4 = 0) :
    L.length < 2^30 := by
  classical
  by_cases big : 2^30 ≤ L.length
  · have hi : (1073741824:Int) ≤ L.length := by omega
    have pos := (positive L u V 0 (fun _ => 1)).2 rfl (by rw [Sconst]; omega)
    have row : ∀ x ∈ L, S L (fun y =>
        ((1:Int)*1)*tr V (fun i => u x i ^^ u y i) 0) =
        (2:Int)^61 + (L.length:Int)*(-2147483648) := by
      intro x hx
      have ex : (if x ∈ L then (2:Int)^61 else 0) = (2:Int)^61 := if_pos hx
      rw [← Sconst L (-2147483648),← ex,
        ← single L nd x,← Sadd]
      apply Scongr
      intro y hy
      rw [eval61 _ _ len (div x hx y hy)]
      simp [sep x hx y hy,Int.sub_eq_add_neg]
    unfold energy at pos
    rw [Scongr row,Sconst] at pos
    have neg : (2:Int)^61 + (L.length:Int)*(-2147483648) ≤ 0 := by omega
    have h := Int.mul_nonpos_of_nonneg_of_nonpos (Int.ofNat_nonneg L.length) neg
    omega
  · exact Nat.lt_of_not_ge big

-- Pad shorter vectors by zero coordinates.
theorem shortCode (V : List α) (n : V.length ≤ 61) (all : ∀ i, i ∈ V)
    (L : List (α → Bool)) (nd : L.Nodup)
    (div : ∀ x ∈ L, ∀ y ∈ L, wt V (fun i => x i ^^ y i) % 4 = 0) :
    L.length < 2^30 := by
  let W := V.map some ++ List.replicate (61 - V.length) none
  let u := fun (x : α → Bool) (i : Option α) => i.elim false x
  have pad (x y : α → Bool) :
      wt W (fun i => u x i ^^ u y i) = wt V (fun i => x i ^^ y i) := by
    unfold W
    generalize 61 - V.length = k
    clear all n div
    induction V with
    | nil =>
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [List.replicate_succ]
        exact (Nat.zero_add _).trans ih
    | cons a V ih =>
      change (x a ^^ y a).toNat + _ = (x a ^^ y a).toNat + _
      exact congrArg (fun z => (x a ^^ y a).toNat + z) ih
  apply length61 L nd u W (by simp [W];omega)
  · intro x hx y hy
    rw [pad]
    constructor
    · intro h
      funext i
      have z : ¬ (x i ^^ y i) = true := by
        intro e
        have p := (positiveBit V (fun j => x j ^^ y j)).mpr ⟨i,all i,e⟩
        exact (Nat.ne_of_gt p) h
      cases a : x i <;> cases b : y i <;> simp_all
    · intro h; subst y; simp [wt,constantSum]
  · intro x hx y hy
    rw [pad]; exact div x hx y hy

#print axioms shortCode



-- A binary linear span with no assumptions about an ambient rank.
abbrev Vec (α : Type) := α → Bool
def plus (x y : Vec α) : Vec α := fun i => x i ^^ y i
def zeroV : Vec α := fun _ => false

theorem swap (x y : Vec α) : plus x y = plus y x := by
  funext i; simp [plus,Bool.xor_comm]
theorem cancel (x y : Vec α) : plus (plus x y) y = x := by
  funext i; simp [plus]
theorem cancelLeft (x y : Vec α) : plus x (plus x y) = y := by
  funext i; simp [plus]
theorem assoc (x y z : Vec α) : plus (plus x y) z = plus x (plus y z) := by
  funext i; simp [plus,Bool.xor_assoc]

inductive Span (R : List (Vec α)) : Vec α → Prop
  | zero : Span R zeroV
  | row {x} : x ∈ R → Span R x
  | add {x y} : Span R x → Span R y → Span R (plus x y)

theorem spanCons (r : Vec α) (R : List (Vec α)) (x : Vec α) :
    Span (r::R) x ↔ Span R x ∨ Span R (plus r x) := by
  constructor
  · intro h
    induction h with
    | zero => exact Or.inl .zero
    | @row a ha =>
      rcases List.mem_cons.mp ha with e|m
      · subst a
        have eq : plus r r = zeroV := by funext i; simp [plus,zeroV]
        rw [eq]; exact Or.inr .zero
      · exact Or.inl (.row m)
    | @add a b _ _ ih jh =>
      rcases ih with i|i <;> rcases jh with j|j
      · exact Or.inl (.add i j)
      · right
        rw [swap a b,← assoc]
        exact .add j i
      · right
        rw [← assoc]
        exact .add i j
      · have e : plus (plus r a) (plus r b) = plus a b := by
          funext k; unfold plus; cases r k <;> cases a k <;> cases b k <;> rfl
        left; rw [← e]; exact .add i j
  · have lift : ∀ z, Span R z → Span (r::R) z := by
      intro z hz
      induction hz with
      | zero => exact .zero
      | row m => exact .row (List.mem_cons_of_mem _ m)
      | add _ _ i j => exact .add i j
    rintro (h|h)
    · exact lift _ h
    · have h' := Span.add (Span.row (List.mem_cons_self (a := r) (l := R))) (lift _ h)
      rwa [cancelLeft] at h'

-- A new generator either leaves the span unchanged or doubles it.
structure BasisCount (R : List (Vec α)) where
  words : List (Vec α)
  distinct : words.Nodup
  exactSpan : ∀ x, x ∈ words ↔ Span R x
  dim : Nat
  size : words.length = 2^dim

theorem enumerateSpan (R : List (Vec α)) : Nonempty (BasisCount R) := by
  classical
  induction R with
  | nil =>
    refine ⟨⟨[zeroV],by simp,?_,0,rfl⟩⟩
    intro x
    constructor
    · intro h; simp at h; subst x; exact .zero
    · intro h
      induction h with
      | zero => simp
      | row m => simp at m
      | add _ _ i j => simp at i j; simp [i,j,show plus (zeroV : Vec α) zeroV = zeroV by rfl]
  | cons r R ih =>
    obtain ⟨b⟩ := ih
    by_cases h : Span R r
    · refine ⟨⟨b.words,b.distinct,?_,b.dim,b.size⟩⟩
      intro x
      rw [b.exactSpan,spanCons]
      refine ⟨Or.inl,?_⟩
      rintro (m|m)
      · exact m
      · have e := Span.add h m
        rwa [cancelLeft] at e
    · refine ⟨⟨b.words ++ b.words.map (plus r),?_,?_,b.dim+1,?_⟩⟩
      · apply List.pairwise_append.mpr
        refine ⟨b.distinct, List.pairwise_map.mpr (List.Pairwise.imp ?_ b.distinct), ?_⟩
        · intro x y ne eq
          have e := congrArg (plus r) eq
          rw [cancelLeft,cancelLeft] at e
          exact ne e
        · intro a ha c hc eq
          obtain ⟨y,hy,ey⟩ := List.mem_map.mp hc
          subst c; subst a
          have e := Span.add ((b.exactSpan _).mp ha) ((b.exactSpan _).mp hy)
          rw [cancel] at e
          exact h e
      · intro x
        rw [List.mem_append,b.exactSpan,spanCons]
        apply or_congr_right
        constructor
        · intro m
          obtain ⟨y,hy,ey⟩ := List.mem_map.mp m
          subst x; rw [cancelLeft]; exact (b.exactSpan _).mp hy
        · intro m
          exact List.mem_map.mpr ⟨plus r x,(b.exactSpan _).mpr m,cancelLeft _ _⟩
      · rw [List.length_append,List.length_map,b.size,Nat.pow_succ]; omega

noncomputable def rank (R : List (Vec α)) := (Classical.choice (enumerateSpan R)).dim


theorem symIP (V : List α) (x y : Vec α) : ip V x y = ip V y x := by
  have e : (fun i => (x i && y i).toNat) = (fun i => (y i && x i).toNat) := by
    funext i; rw [Bool.and_comm]
  unfold ip
  rw [e]

theorem spanOrth (V : List α) (R : List (Vec α))
    (orth : ∀ x ∈ R, ∀ y ∈ R, ip V x y = 0)
    {x y : Vec α} (hx : Span R x) (hy : Span R y) : ip V x y = 0 := by
  have h : ∀ z, Span R z → ∀ v ∈ R, ip V z v = 0 := by
    intro z hz
    induction hz with
    | zero => intro v _; simp [zeroV,ip,constantSum]
    | row m => exact orth _ m
    | add _ _ i j =>
      intro v mv
      unfold plus
      rw [ipAdd,i v mv,j v mv]
  induction hx with
  | zero => simp [zeroV,ip,constantSum]
  | row m => rw [symIP];exact h _ hy _ m
  | add _ _ i j =>
    unfold plus;rw [ipAdd,i,j]

theorem weightXor (V : List α) (x y : Vec α) :
    wt V (plus x y) + 2 * total V (fun i => (x i && y i).toNat) =
    wt V x + wt V y := by
  induction V with
  | nil => rfl
  | cons a V ih =>
    unfold wt plus total at *
    simp only [List.map_cons,List.sum_cons] at *
    cases x a <;> cases y a <;> simp <;> omega

theorem spanFour (V : List α) (R : List (Vec α))
    (orth : ∀ x ∈ R, ∀ y ∈ R, ip V x y = 0)
    (div : ∀ x ∈ R, wt V x % 4 = 0)
    {x : Vec α} (hx : Span R x) : wt V x % 4 = 0 := by
  induction hx with
  | zero => simp [wt,zeroV,constantSum]
  | row m => exact div _ m
  | @add a b ha hb i j =>
    have e := spanOrth V R orth ha hb
    unfold ip at e
    have := weightXor V a b
    omega

theorem rank29 (V : List α) (n : V.length ≤ 61) (all : ∀ i, i ∈ V)
    (R : List (Vec α)) (orth : ∀ x ∈ R, ∀ y ∈ R, ip V x y = 0)
    (div : ∀ x ∈ R, wt V x % 4 = 0) : rank R ≤ 29 := by
  let b := Classical.choice (enumerateSpan R)
  have e := shortCode V n all b.words b.distinct (by
    intro x hx y hy
    exact spanFour V R orth div
      (Span.add ((b.exactSpan x).mp hx) ((b.exactSpan y).mp hy)))
  rw [b.size] at e
  change b.dim ≤ 29
  by_cases h : 30 ≤ b.dim
  · exact False.elim ((Nat.not_le_of_lt e) (Nat.pow_le_pow_right (by decide) h))
  · omega

end PC90318.Walsh

namespace PC90318.Graph
open Walsh
variable {α : Type} (G : Graph α) [DecidableEq α]

noncomputable def binaryRank := Walsh.rank (G.V.map G.adj)

theorem adjacencyRank (flat : G.Flat) (conn : G.Connected)
    (odd : G.V.length % 2 = 1) (small : G.V.length ≤ 61) :
    G.binaryRank ≤ 29 := by
  apply rank29 G.V small G.complete
  · intro x hx y hy
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    by_cases h : a = b
    · subst b
      have m := G.degreeFour flat conn odd a
      rw [G.degTotal] at m
      simp only [ip,Bool.and_self]
      omega
    · exact flat.1 a b h
  · intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    have m := G.degreeFour flat conn odd a
    rwa [G.degTotal] at m

#print axioms adjacencyRank


theorem reductionWithRank (flat : G.Flat) (conn : G.Connected)
    (odd : G.V.length % 2 = 1) (base : α)
    (degree : 16 ≤ G.deg base)
    (data : ∀ x L, G.Cover x (fun y => decide (0 < G.codeg x y)) L →
       Nonempty (Remaining G.V.length (G.deg x) G.binaryRank L.flatten.length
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
        have := w.lowerRank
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


#print axioms reductionWithRank
end PC90318.Graph

