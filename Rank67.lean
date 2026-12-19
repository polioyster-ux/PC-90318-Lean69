import LayerParity

namespace PC90318.Walsh
variable {α β : Type}

theorem at67 : (gauss 67).1 = -8589934592 := by decide +kernel
theorem eval67 (V : List α) (d : α → Bool)
    (len : V.length = 67) (div : wt V d % 4 = 0) :
    tr V d 0 = (if wt V d = 0 then (2:Int)^67 else 0) - 17179869184 := by
  obtain ⟨a,b⟩ := extremes V d
  have p := congrArg Prod.fst (phase V d)
  have ne : wt V d ≠ V.length := by omega
  rw [if_neg ne] at b
  simp only [len,at67,rot,div] at p
  unfold mass at a
  unfold alt at b
  rw [len] at a
  by_cases z : wt V d = 0 <;> simp [z] at a ⊢ <;> omega
theorem length67 (L : List β) (nd : L.Nodup) (u : β → α → Bool)
    (V : List α) (len : V.length = 67)
    (sep : ∀ x ∈ L, ∀ y ∈ L, wt V (fun i => u x i ^^ u y i) = 0 ↔ x = y)
    (div : ∀ x ∈ L, ∀ y ∈ L, wt V (fun i => u x i ^^ u y i) % 4 = 0) :
    L.length < 2^33 := by
  classical
  by_cases big : 2^33 ≤ L.length
  · have hi : (8589934592:Int) ≤ L.length := by omega
    have pos := (positive L u V 0 (fun _ => 1)).2 rfl (by rw [Sconst]; omega)
    have row : ∀ x ∈ L, S L (fun y =>
        ((1:Int)*1)*tr V (fun i => u x i ^^ u y i) 0) =
        (2:Int)^67 + (L.length:Int)*(-17179869184) := by
      intro x hx
      have ex : (if x ∈ L then (2:Int)^67 else 0) = (2:Int)^67 := if_pos hx
      rw [← Sconst L (-17179869184),← ex,
        ← single L nd x,← Sadd]
      apply Scongr
      intro y hy
      rw [eval67 _ _ len (div x hx y hy)]
      simp [sep x hx y hy,Int.sub_eq_add_neg]
    unfold energy at pos
    rw [Scongr row,Sconst] at pos
    have neg : (2:Int)^67 + (L.length:Int)*(-17179869184) ≤ 0 := by omega
    have h := Int.mul_nonpos_of_nonneg_of_nonpos (Int.ofNat_nonneg L.length) neg
    omega
  · exact Nat.lt_of_not_ge big

-- Pad shorter vectors by zero coordinates.
theorem shortCode67 (V : List α) (n : V.length ≤ 67) (all : ∀ i, i ∈ V)
    (L : List (α → Bool)) (nd : L.Nodup)
    (div : ∀ x ∈ L, ∀ y ∈ L, wt V (fun i => x i ^^ y i) % 4 = 0) :
    L.length < 2^33 := by
  let W := V.map some ++ List.replicate (67 - V.length) none
  let u := fun (x : α → Bool) (i : Option α) => i.elim false x
  have pad (x y : α → Bool) :
      wt W (fun i => u x i ^^ u y i) = wt V (fun i => x i ^^ y i) := by
    unfold W
    generalize 67 - V.length = k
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
  apply length67 L nd u W (by simp [W];omega)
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

#print axioms shortCode67

theorem rank32 (V : List α) (n : V.length ≤ 67) (all : ∀ i, i ∈ V)
    (R : List (Vec α)) (orth : ∀ x ∈ R, ∀ y ∈ R, ip V x y = 0)
    (div : ∀ x ∈ R, wt V x % 4 = 0) : rank R ≤ 32 := by
  let b := Classical.choice (enumerateSpan R)
  have e := shortCode67 V n all b.words b.distinct (by
    intro x hx y hy
    exact spanFour V R orth div
      (Span.add ((b.exactSpan x).mp hx) ((b.exactSpan y).mp hy)))
  rw [b.size] at e
  change b.dim ≤ 32
  by_cases h : 33 ≤ b.dim
  · exact False.elim ((Nat.not_le_of_lt e) (Nat.pow_le_pow_right (by decide) h))
  · omega

end PC90318.Walsh

namespace PC90318.Graph
open Walsh
variable {α : Type} (G : Graph α) [DecidableEq α]

theorem adjacencyRank67 (flat : G.Flat) (conn : G.Connected)
    (odd : G.V.length % 2 = 1) (small : G.V.length ≤ 67) :
    G.binaryRank ≤ 32 := by
  apply rank32 G.V small G.complete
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
#print axioms adjacencyRank67
end PC90318.Graph


