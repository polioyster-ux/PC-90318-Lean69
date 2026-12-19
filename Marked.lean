import Local
namespace PC90318.Graph.Local12
open Walsh
variable {α : Type} {I B : List α} {M : α → α → Bool}

def charge (I B : List α) (M : α → α → Bool) (i : α) :=
  total (B.filter (M i)) (fun b => size I M b - 2)

theorem weightCharge (h : Conditions I B M) {i : α} (mi : i ∈ I) :
    weight I B M i = 34 + charge I B M i := by
  have n : (B.filter (M i)).length = 11 := by rw [filterSum];exact h.occurrences i mi
  have eq : total I (count B M i) = total (B.filter (M i)) (size I M) := by
    unfold count
    rw [swapTotal I B (fun j b => (M i b && M j b).toNat),sumFiltered]
    apply totalEq;intro b _
    cases e : M i b <;> simp [size,wt,constantSum]
  have dec : total (B.filter (M i)) (size I M) =
      total (B.filter (M i)) (fun b => 2 + (size I M b - 2)) := by
    apply totalEq;intro b mb
    have := h.sizes b (List.mem_filter.mp mb).1
    simp at this;omega
  unfold weight charge
  rw [total_add,constantSum,h.twelve,eq,dec,total_add,constantSum,n]
  omega

theorem maximal (L : List α) (f : α → Nat) (p : 0 < L.length) :
    ∃ i ∈ L, ∀ j ∈ L, f j ≤ f i := by
  induction L with
  | nil => simp at p
  | cons a L ih =>
    by_cases q : 0 < L.length
    · obtain ⟨i,mi,t⟩ := ih q
      by_cases e : f a ≤ f i
      · refine ⟨i,List.mem_cons_of_mem _ mi,?_⟩
        intro j mj;rcases List.mem_cons.mp mj with rfl|u
        · exact e
        · exact t j u
      · refine ⟨a,by simp,?_⟩
        intro j mj;rcases List.mem_cons.mp mj with rfl|u
        · exact Nat.le_refl _
        · exact Nat.le_trans (t j u) (by omega)
    · have z := List.length_eq_zero_iff.mp (show L.length = 0 by omega)
      subst L;simp

variable [DecidableEq α]

structure Marked (I B : List α) (M : α → α → Bool) (i : α) : Prop where
  mem : i ∈ I
  budget : ∀ j ∈ I, charge I B M j ≤ charge I B M i
  dimension : (I.filter (· != i)).length = 11
  number : (B.filter (M i)).length = 11
  orthogonal : ∀ b ∈ B.filter (M i), ∀ c ∈ B.filter (M i),
    overlap (I.filter (· != i)) M b c % 2 = (decide (b = c)).toNat

theorem chooseMark (h : Conditions I B M) : ∃ i, Marked I B M i := by
  obtain ⟨i,mi,t⟩ := maximal I (charge I B M) (by rw [h.twelve];decide)
  refine ⟨i,mi,t,?_,?_,?_⟩
  · have := removeLength _ i h.labels mi;rw [h.twelve] at this;omega
  · rw [filterSum];exact h.occurrences i mi
  · intro b mb c mc
    obtain ⟨ub,ib⟩ := List.mem_filter.mp mb
    obtain ⟨uc,ic⟩ := List.mem_filter.mp mc
    have eq : overlap I M b c = 1 + overlap (I.filter (· != i)) M b c := by
      unfold overlap;rw [splitPoint _ i h.labels mi,ib,ic];rfl
    by_cases bc : b = c
    · subst c
      have z : overlap I M b b = size I M b := by simp [overlap,size,wt]
      have s := h.sizes b ub
      simp at s ⊢;omega
    · have o := h.intersect b ub c uc bc (by omega)
      simp [bc];omega

#print axioms weightCharge
#print axioms chooseMark

def MarkedParity : Prop :=
  ∀ (I B : List α) (M : α → α → Bool) (i : α), Conditions I B M → Marked I B M i →
    (I.filter (fun j => decide (charge I B M j = 8))).length % 2 = 1

theorem ofMarked (cert : MarkedParity (α := α)) : Classification (α := α) := by
  intro I B M h
  obtain ⟨i,t⟩ := chooseMark h
  have p := cert I B M i h t
  rw [filterSum] at p
  refine Eq.trans (congrArg (· % 2) ?_) p
  unfold special
  apply totalEq;intro j mj
  rw [weightCharge h mj]
  simp [show ∀ n : Nat, 34 + n = 42 ↔ n = 8 by intro n;omega]

theorem boundOfMarked (G : Graph α) (cert : MarkedParity (α := α))
    (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (order : 3 < G.V.length) : 63 ≤ G.V.length :=
  G.boundOfClassification (ofMarked cert) flat conn odd order

#print axioms boundOfMarked
#check boundOfMarked
end PC90318.Graph.Local12
