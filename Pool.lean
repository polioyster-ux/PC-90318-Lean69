import Masks
namespace PC90318.Graph.Local12
open Walsh
variable {F A P : List Nat}

def hits (L : List Nat) (i : Nat) := (L.filter (bit i)).length

theorem Table.full (h : Table F) {i : Nat} (mi : i ∈ rows) : hits F i = 11 := by
  rw [hits,filterSum];exact h.freq i mi

theorem subSum (nd : A.Nodup) (sub : A ⊆ P) (f : Nat → Nat) :
    total A f ≤ total P f := by
  induction A generalizing P with
  | nil => simp [total]
  | cons a A ih =>
    obtain ⟨nm,nu⟩ := List.nodup_cons.mp nd
    have m := sub List.mem_cons_self
    have s : A ⊆ P.erase a := by
      intro b mb
      have ne : b ≠ a := by intro e;subst b;contradiction
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ mb))
    rw [permTotal (List.perm_cons_erase m)]
    exact Nat.add_le_add_left (ih nu s) _

theorem filterSub (s : A ⊆ P) (p : Nat → Bool) : A.filter p ⊆ P.filter p := by
  intro b mb
  obtain ⟨m,e⟩ := List.mem_filter.mp mb
  exact List.mem_filter.mpr ⟨s m,e⟩

theorem hitLe (nd : A.Nodup) (s : A ⊆ P) (i : Nat) : hits A i ≤ hits P i :=
  sizeMono _ _ (nd.sublist List.filter_sublist) (filterSub s (bit i))

theorem costLe (nd : A.Nodup) (s : A ⊆ P) (i : Nat) : cost A i ≤ cost P i :=
  subSum (nd.sublist List.filter_sublist) (filterSub s (bit i)) _

theorem hitExact (nd : A.Nodup) (s : A ⊆ P) {i b : Nat}
    (eq : hits A i = hits P i) (m : b ∈ P) (v : bit i b) : b ∈ A :=
  (List.mem_filter.mp (sizeEqSubset (nd.sublist List.filter_sublist) (filterSub s (bit i))
    eq (List.mem_filter.mpr ⟨m,v⟩))).1

structure Window (F A P : List Nat) : Prop where
  table : Table F
  lower : A.Nodup
  upper : P.Nodup
  sub : A ⊆ F
  cover : F ⊆ P
  fixed : cost A 0 = cost F 0

def fits (b c : Nat) : Bool :=
  if shared b c == 0 then decide (pop b + pop c < 12) else shared b c % 2 == 1

theorem fitsEq (b c : Nat) : fits b c ↔ compatible b c := by
  unfold fits compatible
  by_cases z : shared b c = 0 <;> simp [z]

def live (A : List Nat) (b : Nat) : Bool :=
  A.contains b || (A.all (fits b) && rows.all (fun i =>
    !bit i b || (decide (hits A i < 11) && decide (cost A i + (pop b - 2) ≤ cost A 0))))

def prune (A P : List Nat) := P.filter (live A)

namespace Window
theorem keep (w : Window F A P) {b : Nat} (m : b ∈ F) : live A b := by
  by_cases t : b ∈ A
  · simp [live,t]
  have sub : b :: A ⊆ F := by
    intro a ma;rcases List.mem_cons.mp ma with rfl|u
    · exact m
    · exact w.sub u
  have nd := List.nodup_cons.mpr ⟨t,w.lower⟩
  apply Bool.or_eq_true _ _ |>.mpr
  right;apply Bool.and_eq_true _ _ |>.mpr
  constructor
  · apply List.all_eq_true.mpr;intro c mc
    exact (fitsEq _ _).mpr (w.table.fits _ m _ (w.sub mc) (by intro eq;subst c;contradiction))
  · apply List.all_eq_true.mpr;intro i mi
    cases v : bit i b with
    | false => simp
    | true =>
      have l := hitLe nd sub i
      rw [w.table.full mi,hits,List.filter_cons_of_pos v,List.length_cons] at l
      have u := Nat.le_trans (costLe nd sub i) (w.table.budget i mi)
      rw [← w.fixed] at u
      have eq : cost (b :: A) i = pop b - 2 + cost A i := by
        unfold cost charge;rw [List.filter_cons_of_pos v];rfl
      rw [eq] at u
      simp only [v,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq]
      unfold hits;omega

theorem narrow (w : Window F A P) : Window F A (prune A P) :=
  ⟨w.table,w.lower,w.upper.sublist List.filter_sublist,w.sub,
    fun _ m => List.mem_filter.mpr ⟨w.cover m,w.keep m⟩,w.fixed⟩



def demand (A P : List Nat) := P.filter (fun b =>
  A.contains b || rows.any (fun i => bit i b && hits P i == 11))

theorem grow (w : Window F A P) : Window F (demand A P) P := by
  have nd : (demand A P).Nodup := w.upper.sublist List.filter_sublist
  have ext : A ⊆ demand A P := by
    intro b m
    exact List.mem_filter.mpr ⟨w.cover (w.sub m),by simp [m]⟩
  have sub : demand A P ⊆ F := by
    intro b mb
    obtain ⟨mp,h⟩ := List.mem_filter.mp mb
    rcases (Bool.or_eq_true _ _).mp h with old|new
    · exact w.sub (by simpa using old)
    obtain ⟨i,mi,t⟩ := List.any_eq_true.mp new
    obtain ⟨v,e⟩ := (Bool.and_eq_true _ _).mp t
    exact hitExact w.table.unique w.cover ((w.table.full mi).trans (eq_of_beq e).symm) mp v
  refine ⟨w.table,nd,w.upper,sub,w.cover,Nat.le_antisymm (costLe nd sub 0) ?_⟩
  rw [← w.fixed];exact costLe w.lower ext 0

def possible (A P : List Nat) : Bool :=
  A.all (fun b => A.all (fun c => b == c || fits b c)) &&
  rows.all (fun i => decide (hits A i ≤ 11) && decide (11 ≤ hits P i) &&
    decide (cost A i ≤ cost A 0) && decide (0 < cost P i))

theorem feasible (w : Window F A P) : possible A P := by
  unfold possible
  simp only [Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,
    decide_eq_true_eq]
  constructor
  · intro b mb c mc
    by_cases ne : b = c
    · exact .inl ne
    exact .inr ((fitsEq _ _).mpr (w.table.fits _ (w.sub mb) _ (w.sub mc) ne))
  · intro i mi
    have low := hitLe w.lower w.sub i
    have high := hitLe w.table.unique w.cover i
    rw [w.table.full mi] at low high
    rw [w.fixed]
    exact ⟨⟨⟨low,high⟩,Nat.le_trans (costLe w.lower w.sub i) (w.table.budget i mi)⟩,
      Nat.lt_of_lt_of_le (w.table.positive i mi) (costLe w.table.unique w.cover i)⟩

theorem done (w : Window F A P) (full : ∀ i ∈ rows, hits A i = 11) : F ⊆ A := by
  intro b mb
  have s := (w.table.allowed b mb).2
  have pos : 0 < pop b := by simp at s;omega
  obtain ⟨i,mi,v⟩ := (positiveBit rows (fun i => bit i b)).mp pos
  exact hitExact w.lower w.sub ((full i mi).trans (w.table.full mi).symm) mb v

def parity (A : List Nat) := (rows.filter (fun i => cost A i == 8)).length % 2 == 1

theorem conclude (w : Window F A P) (full : ∀ i ∈ rows, hits A i = 11)
    (t : parity A) : conclusion F := by
  have eq : cost F = cost A := funext (fun i =>
    Nat.le_antisymm (costLe w.table.unique (w.done full) i) (costLe w.lower w.sub i))
  unfold conclusion;rw [eq]
  simpa [parity] using t

#print axioms narrow
#print axioms grow
#print axioms feasible
#print axioms conclude


theorem includeOne (w : Window F A P) {b : Nat} (mb : b ∈ F) (nb : b ∉ A) :
    Window F (b :: A) P := by
  have nd := List.nodup_cons.mpr ⟨nb,w.lower⟩
  have sub : b :: A ⊆ F := by
    intro c mc
    rcases List.mem_cons.mp mc with rfl|u
    · exact mb
    · exact w.sub u
  refine ⟨w.table,nd,w.upper,sub,w.cover,Nat.le_antisymm (costLe nd sub 0) ?_⟩
  rw [← w.fixed]
  exact costLe w.lower (by intro a ma;exact List.mem_cons_of_mem _ ma) 0

theorem excludeOne (w : Window F A P) {b : Nat} (nb : b ∉ F) :
    Window F A (P.filter (· != b)) := by
  refine ⟨w.table,w.lower,w.upper.sublist List.filter_sublist,w.sub,?_,w.fixed⟩
  intro c mc
  have ne : c ≠ b := by intro e;subst c;contradiction
  exact List.mem_filter.mpr ⟨w.cover mc,by simp [ne]⟩

def within (u b c : Nat) := rows.all (fun i => !bit i u || bit i b || bit i c)
theorem insideOf {u b c : Nat} (v : within u b c) : inside rows bit u b c := by
  intro i mi h
  have := List.all_eq_true.mp v i mi
  simpa [h] using this

def clash (A : List Nat) (b c u v : Nat) : Bool :=
  A.contains b && A.contains c && A.contains u && A.contains v &&
  b != c && decide (0 < shared b c) && pop u == 2 && pop v == 2 &&
  within u b c && within v b c && shared u v == 0

theorem noClash (w : Window F A P) (b c u v : Nat) (bad : clash A b c u v) : False := by
  simp only [clash,Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne,decide_eq_true_eq,
    beq_iff_eq] at bad
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨mb,mc⟩,mu⟩,mv⟩,ne⟩,p⟩,tu⟩,tv⟩,su⟩,sv⟩,zero⟩ := bad
  have h := w.table.forced _ (w.sub mb) _ (w.sub mc) ne p _ (w.sub mu) _ (w.sub mv)
    tu tv (insideOf su) (insideOf sv)
  omega

inductive Proof where
  | reject
  | finish
  | conflict (b c u v : Nat)
  | step (next : Proof)
  | split (b : Nat) (yes no : Proof)

def verify (A P : List Nat) : Proof → Bool
  | .reject => !possible A P
  | .finish => rows.all (fun i => hits A i == 11) && parity A
  | .conflict b c u v => clash A b c u v
  | .step next =>
    let Q := prune A P
    verify (demand A Q) Q next
  | .split b yes no =>
    !A.contains b && verify (b :: A) P yes && verify A (P.filter (· != b)) no

theorem sound (w : Window F A P) (pr : Proof) (ok : verify A P pr) : conclusion F := by
  induction pr generalizing A P with
  | reject => simp [verify,w.feasible] at ok
  | finish =>
    rw [verify] at ok
    obtain ⟨full,t⟩ := (Bool.and_eq_true _ _).mp ok
    exact w.conclude (fun i mi => eq_of_beq (List.all_eq_true.mp full i mi)) t
  | conflict b c u v => exact False.elim (w.noClash b c u v (by simpa only [verify] using ok))
  | step next ih => rw [verify] at ok;exact ih w.narrow.grow ok
  | split b yes no ih jh =>
    simp only [verify,Bool.and_eq_true,Bool.not_eq_true] at ok
    by_cases m : b ∈ F
    · have nb : b ∉ A := by intro h;have := ok.1.1;simp [h] at this
      exact ih (w.includeOne m nb) ok.1.2
    · exact jh (w.excludeOne m) ok.2
end Window
#print axioms Window.sound

def star (F : List Nat) := F.filter (bit 0)
def allMasks := (List.range 4096).filter (fun b => [2,4,6,8].contains (pop b))

theorem start (h : Table F) : Window F (star F) allMasks := by
  have sub : star F ⊆ F := List.filter_sublist.subset
  refine ⟨h,h.unique.sublist List.filter_sublist,List.nodup_range.sublist List.filter_sublist,
    sub,?_,?_⟩
  · intro b mb
    obtain ⟨lo,sz⟩ := h.allowed b mb
    exact List.mem_filter.mpr ⟨List.mem_range.mpr lo,List.contains_iff_mem.mpr sz⟩
  · unfold cost charge star
    rw [List.filter_filter]
    simp

def Covered (A : List Nat) : Prop := ∃ pr, Window.verify A allMasks pr = true

theorem boundOfCover {α : Type} (G : Graph α) [DecidableEq α]
    (cert : ∀ F, Table F → Covered (star F))
    (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (order : 3 < G.V.length) : 63 ≤ G.V.length := by
  refine boundOfMasks G ?_ flat conn odd order
  intro F h
  obtain ⟨pr,ok⟩ := cert F h
  exact (start h).sound pr ok

#print axioms boundOfCover
#check boundOfCover
end PC90318.Graph.Local12

