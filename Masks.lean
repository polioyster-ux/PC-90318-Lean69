import Marked
namespace PC90318.Graph.Local12
open Walsh
variable {α : Type} {I B : List α} {M : α → α → Bool}

def pack (M : α → α → Bool) (b : α) : List α → Nat
  | [] => 0
  | i :: L => (M i b).toNat + 2 * pack M b L

def bit (j b : Nat) : Bool := b.testBit j
def rows := List.range 12

theorem packBound (M : α → α → Bool) (b : α) (L : List α) :
    pack M b L < 2 ^ L.length := by
  induction L with
  | nil => simp [pack]
  | cons i L ih =>
    rw [pack,List.length_cons,Nat.pow_succ]
    cases M i b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

theorem packBit (M : α → α → Bool) (b d : α) (L : List α) {j : Nat} (hj : j < L.length) :
    bit j (pack M b L) = M (L.getD j d) b := by
  induction L generalizing j with
  | nil => simp at hj
  | cons i L ih =>
    cases j with
    | zero =>
      simp only [bit,pack,Nat.testBit_zero,List.getD_cons_zero]
      cases M i b <;> simp <;> omega
    | succ j =>
      have div : pack M b (i :: L) / 2 = pack M b L := by
        rw [pack];cases M i b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega
      rw [bit,Nat.testBit_succ,div,List.getD_cons_succ]
      exact ih (by simpa using hj)

theorem unpack (d : α) (L : List α) :
    (List.range L.length).map (fun j => L.getD j d) = L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map]
    simp [List.getD] at ih
    simp [Function.comp_def,ih]

theorem permTotal {L R : List α} (e : L.Perm R) (f : α → Nat) :
    total L f = total R f := by
  induction e with
  | nil => rfl
  | cons a _ ih => simp only [total,List.map_cons,List.sum_cons] at *;rw [ih]
  | swap a b l => simp [total,Nat.add_left_comm]
  | trans _ _ h g => exact h.trans g

structure Encoding (I : List α) (M : α → α → Bool) (d : α)
    (p : Nat → α) (q : α → Nat) : Prop where
  perm : (rows.map p).Perm I
  first : p 0 = d
  bound : ∀ b, q b < 4096
  read : ∀ j ∈ rows, ∀ b, bit j (q b) = M (p j) b

theorem encode [DecidableEq α] (h : Conditions I B M) {d : α} (md : d ∈ I) :
    ∃ p q, Encoding I M d p q := by
  let L := d :: I.erase d
  have pm : L.Perm I := (List.perm_cons_erase md).symm
  have n : L.length = 12 := pm.length_eq.trans h.twelve
  refine ⟨fun j => L.getD j d,fun b => pack M b L,?_,rfl,?_,?_⟩
  · rw [rows,← n,unpack];exact pm
  · intro b;have u := packBound M b L;rw [n] at u;exact u
  · intro j mj b;exact packBit M b d L (by rw [n];exact List.mem_range.mp mj)


variable {d : α} {p : Nat → α} {q : α → Nat}

namespace Encoding
theorem label (e : Encoding I M d p q) {j : Nat} (mj : j ∈ rows) : p j ∈ I :=
  e.perm.mem_iff.mp (List.mem_map.mpr ⟨j,mj,rfl⟩)

theorem sum (e : Encoding I M d p q) {f : Nat → Nat} {g : α → Nat}
    (t : ∀ j ∈ rows, f j = g (p j)) : total rows f = total I g := by
  rw [← permTotal e.perm,mapTotal]
  exact totalEq t

theorem sizes (e : Encoding I M d p q) (b : α) : size rows bit (q b) = size I M b := by
  unfold size wt;apply e.sum;intro j mj;dsimp only;rw [e.read j mj]

theorem meet (e : Encoding I M d p q) (b c : α) :
    overlap rows bit (q b) (q c) = overlap I M b c := by
  apply e.sum;intro j mj;rw [e.read j mj,e.read j mj]

theorem inj (e : Encoding I M d p q) (h : Conditions I B M)
    {b c : α} (mb : b ∈ B) (mc : c ∈ B) (ne : b ≠ c) : q b ≠ q c := by
  intro eq
  have t : overlap I M b c = size I M b := by
    rw [← e.meet,← e.sizes,eq];simp [size,overlap,wt]
  have s := h.sizes b mb
  simp at s
  have := h.intersect b mb c mc ne (by omega)
  omega

theorem unique (e : Encoding I M d p q) (h : Conditions I B M) :
    (B.map q).Nodup := by
  unfold List.Nodup;rw [List.pairwise_map]
  exact List.Pairwise.imp_of_mem (fun a b ne => e.inj h a b ne) h.columns

theorem contained (e : Encoding I M d p q) {a b c : α}
    (u : inside rows bit (q a) (q b) (q c)) : inside I M a b c := by
  intro i mi
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp (e.perm.mem_iff.mpr mi)
  have := u j mj
  rwa [e.read j mj,e.read j mj,e.read j mj] at this

theorem freq (e : Encoding I M d p q) (B : List α) {j : Nat} (mj : j ∈ rows) :
    wt (B.map q) (bit j) = wt B (M (p j)) := by
  unfold wt;rw [mapTotal]
  apply totalEq;intro b _;rw [e.read j mj]

theorem cost (e : Encoding I M d p q) (B : List α) {j : Nat} (mj : j ∈ rows) :
    charge rows (B.map q) bit j = charge I B M (p j) := by
  unfold charge;rw [sumFiltered,mapTotal,sumFiltered]
  apply totalEq;intro b _;rw [e.read j mj,e.sizes]

theorem eight (e : Encoding I M d p q) (B : List α) :
    (rows.filter (fun j => decide (charge rows (B.map q) bit j = 8))).length =
    (I.filter (fun j => decide (charge I B M j = 8))).length := by
  rw [filterSum,filterSum]
  apply e.sum;intro j mj;rw [e.cost B mj]
end Encoding

#print axioms encode
#print axioms Encoding.eight



theorem chargePos (h : Conditions I B M) {i : α} (mi : i ∈ I) :
    0 < charge I B M i := by
  classical
  have large : ∃ j ∈ I, i ≠ j ∧ count B M i j ≠ 1 := by
    apply Classical.byContradiction;intro no
    apply h.nonminimal i mi;intro j mj ij
    exact Classical.byContradiction (fun u => no ⟨j,mj,ij,u⟩)
  obtain ⟨j,mj,ij,t⟩ := large
  have diag : count B M i i = 11 := by
    simpa [count,wt] using h.occurrences i mi
  have l := removeLength _ i h.labels mi
  have m : j ∈ I.filter (· != i) := List.mem_filter.mpr ⟨mj,by simp [ij.symm]⟩
  have nd := h.labels.sublist (List.filter_sublist (p := (· != i)))
  have l' := removeLength _ j nd m
  have w := weightCharge h mi
  unfold weight at w
  rw [splitPoint _ i h.labels mi,splitPoint _ j nd m,diag] at w
  have low : total ((I.filter (· != i)).filter (· != j)) (fun _ => 2) ≤
      total ((I.filter (· != i)).filter (· != j)) (fun k => 1 + count B M i k) := by
    apply sumLe;intro k mk
    have := h.pairs i mi k (List.mem_filter.mp (List.mem_filter.mp mk).1).1
    omega
  rw [constantSum] at low
  have := h.twelve
  have := h.pairs i mi j mj
  omega

def cost (F : List Nat) (i : Nat) := charge rows F bit i
def pop (b : Nat) := size rows bit b
def shared (b c : Nat) := overlap rows bit b c
def good (b : Nat) : Prop := b < 4096 ∧ pop b ∈ [2,4,6,8]
def compatible (b c : Nat) : Prop :=
  (shared b c = 0 ∧ pop b + pop c < 12) ∨ shared b c % 2 = 1

structure Table (F : List Nat) : Prop where
  unique : F.Nodup
  allowed : ∀ b ∈ F, good b
  freq : ∀ j ∈ rows, wt F (bit j) = 11
  positive : ∀ j ∈ rows, 0 < cost F j
  budget : ∀ j ∈ rows, cost F j ≤ cost F 0
  fits : ∀ b ∈ F, ∀ c ∈ F, b ≠ c → compatible b c
  forced : ∀ b ∈ F, ∀ c ∈ F, b ≠ c → 0 < shared b c →
    ∀ u ∈ F, ∀ v ∈ F, pop u = 2 → pop v = 2 →
    inside rows bit u b c → inside rows bit v b c → 0 < shared u v

theorem Encoding.table [DecidableEq α] (e : Encoding I M d p q)
    (h : Conditions I B M) (m : Marked I B M d) : Table (B.map q) := by
  refine ⟨e.unique h,?_,?_,?_,?_,?_,?_⟩
  · intro a ma
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp ma
    exact ⟨e.bound b,by rw [pop,e.sizes];exact h.sizes b mb⟩
  · intro j mj;rw [e.freq B mj];exact h.occurrences _ (e.label mj)
  · intro j mj;rw [Local12.cost,e.cost B mj];exact chargePos h (e.label mj)
  · intro j mj
    unfold Local12.cost
    rw [e.cost B mj,e.cost B (show 0 ∈ rows by decide),e.first]
    exact m.budget _ (e.label mj)
  · intro a ma z mz ne
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp ma
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp mz
    unfold compatible shared pop
    rw [e.meet,e.sizes,e.sizes]
    by_cases zero : overlap I M b c = 0
    · exact .inl ⟨zero,Nat.lt_of_not_ge (fun ge => by have := h.gap b mb c mc ge;omega)⟩
    exact .inr (h.intersect b mb c mc (fun bc => ne (congrArg q bc)) (by omega))
  · intro a ma z mz ne t r mr s ms pr ps ur us
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp ma
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp mz
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mr
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp ms
    rw [shared,e.meet] at t ⊢
    rw [pop,e.sizes] at pr ps
    exact h.forced b mb c mc (fun bc => ne (congrArg q bc)) t u mu v mv pr ps
      (e.contained ur) (e.contained us)

#print axioms Encoding.table

def conclusion (F : List Nat) : Prop :=
  (rows.filter (fun j => decide (cost F j = 8))).length % 2 = 1

def MaskParity : Prop := ∀ F : List Nat, Table F → conclusion F

theorem ofMasks [DecidableEq α] (cert : MaskParity) : MarkedParity (α := α) := by
  intro I B M d h t
  obtain ⟨p,q,e⟩ := encode h t.mem
  rw [← e.eight B]
  exact cert _ (e.table h t)

theorem boundOfMasks (G : Graph α) [DecidableEq α] (cert : MaskParity)
    (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (order : 3 < G.V.length) : 63 ≤ G.V.length :=
  boundOfMarked G (ofMasks cert) flat conn odd order

#print axioms boundOfMasks
#check boundOfMasks
end PC90318.Graph.Local12
