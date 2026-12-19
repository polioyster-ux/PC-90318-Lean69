import Branch
namespace PC90318.Graph.Local12
open Walsh Fast
namespace Budget
variable {F A P : List Nat}

def pairs (X : List Nat) := X.filter (fun b => fast b == 2)
def excess (X : List Nat) (i : Nat) :=
  total (X.filter (bit i)) (fun b => fast b - 4)

theorem identity (h : Table F) {i : Nat} (mi : i ∈ rows) :
    cost F i + 2 * hits (pairs F) i = 22 + excess F i := by
  have eq : 2 * hits (pairs F) i =
      total (F.filter (bit i)) (fun b => if fast b == 2 then 2 else 0) := by
    rw [hits,pairs,List.filter_filter]
    rw [← Nat.mul_comm,← constantSum]
    rw [sumFiltered,sumFiltered]
    apply totalEq;intro b _
    cases bit i b <;> cases (fast b == 2) <;> rfl
  have t : 22 = total (F.filter (bit i)) (fun _ => 2) := by
    rw [constantSum,show (F.filter (bit i)).length = 11 from h.full mi]
  rw [eq,t,← Branch.sumEq,Branch.sum,excess,← total_add,← total_add]
  apply totalEq;intro b mb
  have g := (h.allowed b (List.mem_filter.mp mb).1).2
  simp at g;rw [fastEq];rcases g with g|g|g|g <;> rw [g] <;> decide

theorem limit (w : Window F A P) {i : Nat} (mi : i ∈ rows) :
    22 + excess A i ≤ Branch.sum A 0 + 2 * hits (pairs F) i := by
  have sub : excess A i ≤ excess F i :=
    subSum (w.lower.sublist List.filter_sublist) (filterSub w.sub (bit i)) _
  have eq := identity w.table mi
  rw [Branch.sumEq,w.fixed];have := w.table.budget i mi;omega

theorem possible (w : Window F A P) {i : Nat} (mi : i ∈ rows) :
    22 + excess A i ≤ Branch.sum A 0 + 2 * hits (pairs P) i := by
  have := limit w mi
  have t : hits (pairs F) i ≤ hits (pairs P) i :=
    hitLe (w.table.unique.sublist List.filter_sublist) (filterSub w.cover _) i
  omega

def tight (A P : List Nat) (i : Nat) :=
  rows.contains i && (22 + excess A i == Branch.sum A 0 + 2 * hits (pairs P) i)

theorem required (w : Window F A P) {i b : Nat} (v : tight A P i)
    (m : b ∈ pairs P) (t : bit i b) : b ∈ F := by
  simp only [tight,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at v
  have low := limit w v.1
  have nd : (pairs F).Nodup := w.table.unique.sublist List.filter_sublist
  have sub : pairs F ⊆ pairs P := filterSub w.cover _
  have hi := hitLe nd sub i
  exact (List.mem_filter.mp (hitExact nd sub (by omega) m t)).1

def forced (P J : List Nat) := (pairs P).filter (fun b => J.any (fun i => bit i b))
def restrict (P J : List Nat) := P.filter (fun b =>
  (forced P J).all (fun c => b == c || compat b c))

theorem restrictSub (w : Window F A P) {J : List Nat} (t : J.all (tight A P)) :
    F ⊆ restrict P J := by
  intro b mb
  refine List.mem_filter.mpr ⟨w.cover mb,List.all_eq_true.mpr ?_⟩
  intro c mc
  obtain ⟨m,u⟩ := List.mem_filter.mp mc
  obtain ⟨i,mi,v⟩ := List.any_eq_true.mp u
  have cf := required w (List.all_eq_true.mp t i mi) m v
  by_cases e : b = c
  · simp [e]
  rw [compatEq]
  exact (Bool.or_eq_true _ _).mpr (.inr ((fitsEq _ _).mpr (w.table.fits _ mb _ cf e)))

theorem solve (r : Ready A P) (J Q : List Nat)
    (t : J.all (tight A P)) (eq : (restrict P J == Q) = true)
    (pr : Branch.Cert) (ok : Branch.verify Q pr) : Solved A := by
  intro F h s
  have w := r.window h s
  have sub := restrictSub w t
  have nd : (restrict P J).Nodup := w.upper.sublist List.filter_sublist
  rw [eq_of_beq eq] at sub nd
  exact Branch.sound h sub nd pr ok

#print axioms solve

theorem impossible (r : Ready A P) (i : Nat) (mi : i ∈ rows)
    (bad : Branch.sum (Window.demand A P) 0 + 2 * hits (pairs P) i <
      22 + excess (Window.demand A P) i) : Solved A := by
  intro F h s
  exact False.elim (Nat.not_lt_of_ge (possible (r.window h s).grow mi) bad)

#print axioms impossible
end Budget
end PC90318.Graph.Local12
