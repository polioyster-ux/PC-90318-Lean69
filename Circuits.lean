import Pivots
namespace PC90318.Graph.Pivots
open Walsh
variable {α : Type} {P Q : Space α} {I J : List α}

def nullOn (P : Space α) (I : List α) := ∀ f, P f → wt I f % 2 = 0

def Realizes (P : Space α) (I : List α) (u : Vec α) :=
  ∃ f, P f ∧ ∀ i ∈ I, f i = u i

theorem wtSum (I : List α) (u v : Vec α) :
    wt I (plus u v) % 2 = (wt I u + wt I v) % 2 := by
  have t := ipAdd I u v (fun _ => true)
  simp only [ip,Bool.and_true] at t
  simp only [plus,wt];omega

theorem separate (P : Space α) (I : List α) (u : Vec α) (no : ¬ Realizes P I u) :
    ∃ D, D.Sublist I ∧ nullOn P D ∧ wt D u % 2 = 1 := by
  induction I generalizing P u with
  | nil => exact False.elim (no ⟨_,P.zero,by simp⟩)
  | cons i I ih =>
    by_cases h : ∃ f, P f ∧ f i = u i
    · obtain ⟨f,p,e⟩ := h
      have n : ¬ Realizes (cut P [i]) I (plus u f) := by
        rintro ⟨g,q,t⟩
        apply no;refine ⟨plus g f,P.add q.1 p,?_⟩
        intro j mj;rcases List.mem_cons.mp mj with rfl|m
        · simp [plus,q.2 j (by simp),e]
        simp [plus,t j m]
      obtain ⟨D,s,z,w⟩ := ih _ _ n
      have off (g) (q : P g) (gi : g i = false) : wt D g % 2 = 0 :=
        z g ⟨q,by simp [Off,gi]⟩
      have rule (g) (q : P g) (k) (r : P k) (t : g i = k i) :
          wt D g % 2 = wt D k % 2 := by
        have v := off _ (P.add q r) (by simp [plus,t])
        rw [wtSum] at v;omega
      rw [wtSum] at w
      by_cases ex : ∃ g, P g ∧ wt D g % 2 = 1
      · obtain ⟨g,q,a⟩ := ex
        have gi : g i = true := by cases b : g i with
          | true => rfl
          | false => have := off g q b;omega
        have all (v) (r : P v) : wt D v % 2 = (v i).toNat := by
          cases k : v i with
          | false => exact off v r k
          | true => exact (rule v r g q (k.trans gi.symm)).trans a
        refine ⟨i::D,s.cons₂ i,?_,?_⟩
        · intro v r
          change ((v i).toNat + wt D v) % 2 = 0
          have := all v r;omega
        change ((u i).toNat + wt D u) % 2 = 1
        have := all f p;rw [e] at this;omega
      have zz : nullOn P D := by
        intro g q
        have t : wt D g % 2 ≠ 1 := fun k => ex ⟨g,q,k⟩
        omega
      exact ⟨D,s.cons i,zz,by have := zz f p;omega⟩
    have ui : u i = true := by
      cases t : u i with
      | true => rfl
      | false => exact False.elim (h ⟨_,P.zero,t.symm⟩)
    refine ⟨[i],(List.nil_sublist I).cons₂ i,?_,by simp [wt,total,ui]⟩
    intro f p
    have e : f i = false := Bool.eq_false_iff.mpr (fun k => h ⟨f,p,k.trans ui.symm⟩)
    simp [wt,total,e]


variable [DecidableEq α]

omit [DecidableEq α] in
theorem minList (p : List α → Prop) (L : List α) (h : p L) :
    ∃ D, p D ∧ ∀ E, p E → D.length ≤ E.length := by
  by_cases t : ∃ E, p E ∧ E.length < L.length
  · obtain ⟨E,k,l⟩ := t
    exact minList p E k
  exact ⟨L,h,fun E e => Nat.le_of_not_gt (fun a => t ⟨E,e,a⟩)⟩
termination_by L.length

theorem orderedOfSubset {L M : List α} (nd : L.Nodup) (s : L ⊆ M)
    (len : L.length = M.length) : L.Perm M := by
  induction L generalizing M with
  | nil =>
    have eq := List.length_eq_zero_iff.mp len.symm
    subst M;exact List.Perm.refl _
  | cons a L ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    have m := s List.mem_cons_self
    have sub : L ⊆ M.erase a := by
      intro b mb
      apply (List.mem_erase_of_ne (show b ≠ a by intro e;subst b;exact n mb)).mpr
      exact s (List.mem_cons_of_mem _ mb)
    have l : L.length = (M.erase a).length := by
      rw [List.length_erase_of_mem m,← len];simp
    exact (List.Perm.cons _ (ih d sub l)).trans (List.perm_cons_erase m).symm

theorem diffSum {D E : List α} (nd : D.Nodup) (ne : E.Nodup) (s : E ⊆ D) (f : α → Nat) :
    total D f = total E f + total (D.filter (fun i => decide (i ∉ E))) f := by
  have pm : D.Perm (E ++ D.filter (fun i => decide (i ∉ E))) := by
    have n : (E ++ D.filter (fun i => decide (i ∉ E))).Nodup := by
      refine List.pairwise_append.mpr ⟨ne,nd.sublist List.filter_sublist,?_⟩
      intro i mi j mj h;subst j;simp [mi] at mj
    have t : ∀ i, i ∈ D ↔ i ∈ E ++ D.filter (fun i => decide (i ∉ E)) := by
      intro i;simp;by_cases m : i ∈ E <;> simp [m]
      exact s m
    have l := fun {i} => (t i).mp
    exact orderedOfSubset nd (fun _ m => l m) (Nat.le_antisymm (sizeMono _ _ nd (fun _ m => l m)) (sizeMono _ _ n (fun i m => (t i).mpr m)))
  rw [← totalAppend];exact Local12.permTotal pm f

structure Circuit (P : Space α) (D : List α) : Prop where
  nd : D.Nodup
  pos : 0 < D.length
  zero : nullOn P D
  rank : D.length ≤ dim P D + 1

theorem findCircuit (nd : I.Nodup) {u : Vec α} (no : ¬ Realizes P I u) :
    ∃ D, D ⊆ I ∧ Circuit P D ∧ wt D u % 2 = 1 := by
  obtain ⟨L,s,t,h⟩ := separate P I u no
  obtain ⟨D,⟨d,sub,z,w⟩,least⟩ := minList
    (fun D => D.Nodup ∧ D ⊆ I ∧ nullOn P D ∧ wt D u % 2 = 1) L
    ⟨nd.sublist s,s.subset,t,h⟩
  have pos : 0 < D.length := by
    cases D with
    | nil => simp [wt,total] at w
    | cons => simp
  refine ⟨D,sub,⟨d,pos,z,?_⟩,w⟩
  obtain ⟨a,ma⟩ := List.exists_mem_of_ne_nil D (List.length_pos_iff.mp pos)
  have f : Free P (D.erase a) := by
    refine ⟨d.erase a,?_⟩
    intro i mi
    by_cases ex : Realizes P (D.erase a) (delta i)
    · obtain ⟨g,p,e⟩ := ex
      refine ⟨g,p,by simp [e i mi,delta],?_⟩
      intro j mj ne;simp [e j mj,delta,Ne.symm ne]
    obtain ⟨E,ss,b,v⟩ := separate P _ _ ex
    have ee := (d.erase a).sublist ss
    have se : E ⊆ D := fun _ m => List.erase_subset (ss.subset m)
    have len := ss.length_le
    rw [List.length_erase_of_mem ma] at len
    have eu : wt E u % 2 = 0 := by
      by_cases k : wt E u % 2 = 1
      · have := least E ⟨ee,fun _ m => sub (se m),b,k⟩;omega
      omega
    let F := D.filter (fun j => decide (j ∉ E))
    have sum (g) : wt D g = wt E g + wt F g := diffSum d ee se (fun j => (g j).toNat)
    have hF : nullOn P F := by
      intro g pg;have := z g pg;have := b g pg;have := sum g;omega
    have l := least F ⟨d.sublist List.filter_sublist,
      fun _ m => sub (List.mem_filter.mp m).1,hF,by have := sum u;omega⟩
    have le : D.length = E.length + F.length := by
      simpa [constantSum,F] using diffSum d ee se (fun _ => 1)
    have nz : 0 < E.length := by cases E with
      | nil => simp [wt,total] at v
      | cons => simp
    omega
  have le := lower f (show D.erase a ⊆ D from List.erase_subset)
  rw [List.length_erase_of_mem ma] at le;omega
#print axioms findCircuit

