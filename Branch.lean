import Extras
namespace PC90318.Graph.Local12
open Walsh Fast

namespace Branch
variable {F P : List Nat}

def takeCol (P : List Nat) (b : Nat) := P.filter (fun y => y == b || compat b y)
def skipCol (P : List Nat) (b : Nat) := P.filter (· != b)

theorem take (h : Table F) (s : F ⊆ P) {b : Nat} (m : b ∈ F) : F ⊆ takeCol P b := by
  intro y my
  refine List.mem_filter.mpr ⟨s my,?_⟩
  by_cases t : b = y
  · simp [t]
  rw [compatEq]
  exact (Bool.or_eq_true _ _).mpr (.inr ((fitsEq _ _).mpr (h.fits b m y my t)))

theorem skip (s : F ⊆ P) {b : Nat} (n : b ∉ F) : F ⊆ skipCol P b := by
  intro y my;refine List.mem_filter.mpr ⟨s my,?_⟩
  have ne : y ≠ b := by intro e;subst y;contradiction
  simp [ne]

def sum (P : List Nat) (i : Nat) := total (P.filter (bit i)) (fun b => fast b - 2)

theorem sumEq (P : List Nat) (i : Nat) : sum P i = cost P i := by
  simp only [sum,fastEq];rfl

theorem upper (h : Table F) (s : F ⊆ P) {i : Nat} (mi : i ∈ rows) :
    11 ≤ hits P i := by rw [← h.full mi];exact hitLe h.unique s i

theorem costEq (h : Table F) (s : F ⊆ P) (nd : P.Nodup)
    {i : Nat} (mi : i ∈ rows) (n : hits P i = 11) : cost F i = sum P i := by
  rw [sumEq]
  apply Nat.le_antisymm (costLe h.unique s i)
  apply subSum (nd.sublist List.filter_sublist)
  intro b mb
  obtain ⟨m,v⟩ := List.mem_filter.mp mb
  exact List.mem_filter.mpr ⟨hitExact h.unique s ((h.full mi).trans n.symm) m v,v⟩

def exactRows (P : List Nat) := rows.all (fun i => hits P i == 11)
def oddEight (P : List Nat) := (rows.filter (fun i => decide (sum P i = 8))).length % 2 == 1

theorem finish (h : Table F) (s : F ⊆ P) (nd : P.Nodup)
    (e : exactRows P) (odd : oddEight P) : conclusion F := by
  have eq : rows.filter (fun i => decide (cost F i = 8)) =
      rows.filter (fun i => decide (sum P i = 8)) := by
    apply List.filter_congr
    intro i mi;rw [costEq h s nd mi (eq_of_beq (List.all_eq_true.mp e i mi))]
  rw [conclusion,eq];exact eq_of_beq odd

theorem closed (h : Table F) (s : F ⊆ P) (nd : P.Nodup) (e : exactRows P)
    (g : ∀ b ∈ P, 0 < Fast.fast b) : Window F P P := by
  refine ⟨h,nd,nd,?_,s,?_⟩
  · intro b m
    have pos := g b m
    rw [fastEq] at pos
    obtain ⟨i,mi,v⟩ := (positiveBit rows (fun i => bit i b)).mp pos
    exact hitExact h.unique s ((h.full mi).trans (eq_of_beq (List.all_eq_true.mp e i mi)).symm) m v
  · rw [costEq h s nd (show 0 ∈ rows by decide)
      (eq_of_beq (List.all_eq_true.mp e _ (by decide))),sumEq]

inductive Cert where
  | short (i : Nat)
  | zero (i : Nat)
  | split (b : Nat) (yes no : Cert)
  | finish
  | conflict (b c u v : Nat)

def verify (P : List Nat) : Cert → Bool
  | .short i => rows.contains i && decide (hits P i < 11)
  | .zero i => rows.contains i && sum P i == 0
  | .split b yes no => verify (takeCol P b) yes && verify (skipCol P b) no
  | .finish => exactRows P && oddEight P
  | .conflict b c u v => exactRows P && P.all (fun x => decide (0 < fast x)) &&
      Window.clash P b c u v

theorem sound (h : Table F) (s : F ⊆ P) (nd : P.Nodup) (pr : Cert)
    (ok : verify P pr) : conclusion F := by
  induction pr generalizing P with
  | short i =>
    simp only [verify,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at ok
    exact False.elim (Nat.not_lt_of_ge (upper h s ok.1) ok.2)
  | zero i =>
    simp only [verify,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq,sumEq] at ok
    have := costLe h.unique s i
    have := h.positive i ok.1
    omega
  | split b yes no ih jh =>
    rw [verify,Bool.and_eq_true] at ok
    by_cases m : b ∈ F
    · exact ih (take h s m) (nd.sublist List.filter_sublist) ok.1
    · exact jh (skip s m) (nd.sublist List.filter_sublist) ok.2
  | finish =>
    rw [verify,Bool.and_eq_true] at ok
    exact finish h s nd ok.1 ok.2
  | conflict b c u v =>
    simp only [verify,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    exact False.elim ((closed h s nd ok.1.1 ok.1.2).noClash b c u v ok.2)

theorem solve {A : List Nat} (r : Ready A P) (pr : Cert) (ok : verify P pr) : Solved A :=
  fun _ h s => sound h (r.window h s).cover r.2.2.1 pr ok

#print axioms sound
end Branch
end PC90318.Graph.Local12
