import Circuits
namespace PC90318.Graph.Pivots
open Walsh
variable {α : Type} {P Q T : Space α} {I K D : List α}

def times (u v : Vec α) : Vec α := fun i => u i && v i

structure Data (I : List α) (P Q T : Space α) : Prop where
  nd : I.Nodup
  left : ∀ i ∈ I, ∃ f, P f ∧ f i = true
  right : ∀ i ∈ I, ∃ g, Q g ∧ g i = true
  separates : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∃ f g, P f ∧ Q g ∧ times f g i ≠ times f g j
  mul : ∀ f, P f → ∀ g, Q g → T (times f g)
  even : nullOn T I
  ortho : ∀ t, T t → (∀ f, P f → ip I t f = 0) ∧ (∀ g, Q g → ip I t g = 0)

def Live (T : Space α) (i : α) := ∃ f, T f ∧ f i = true

theorem Data.live (d : Data I P Q T) {i : α} (m : i ∈ I) : Live T i := by
  obtain ⟨f,p,e⟩ := d.left i m
  obtain ⟨g,q,t⟩ := d.right i m
  exact ⟨_,d.mul f p g q,by simp [times,e,t]⟩

theorem cutCut (P : Space α) (K D : List α) : cut (cut P K) D = cut P (K ++ D) := by
  have ext (R S : Space α) (h : ∀ u, R u ↔ S u) : R = S := by
    cases R; cases S;congr;funext u;exact propext (h u)
  apply ext;intro u
  change (P u ∧ Off K u) ∧ Off D u ↔ P u ∧ Off (K ++ D) u
  simp only [Off,List.forall_mem_append,and_assoc]

theorem cutEmpty (P : Space α) : cut P [] = P := by
  have ext (R S : Space α) (h : ∀ u, R u ↔ S u) : R = S := by
    cases R; cases S;congr;funext u;exact propext (h u)
  apply ext;intro u;change P u ∧ Off [] u ↔ P u;simp [Off]

noncomputable def cost (P Q : Space α) (I K : List α) := dim (cut P K) I + dim (cut Q K) I

theorem pairCharge (d : Data I P Q T) (z : nullOn (cut T K) D) :
    (∀ f, cut P K f → ∀ g, Q g → ip D f g = 0) ∧
    (∀ f, P f → ∀ g, cut Q K g → ip D f g = 0) := by
  constructor
  · intro f p g q
    exact z _ ⟨d.mul f p.1 g q,fun i m => by simp [times,p.2 i m]⟩
  intro f p g q
  exact z _ ⟨d.mul f p g q.1,fun i m => by simp [times,q.2 i m]⟩

variable [DecidableEq α]

theorem circuitCost (d : Data I P Q T) (s : D ⊆ I) (c : Circuit (cut T K) D)
    (live : ∀ i ∈ D, Live (cut T K) i) :
    2 * cost P Q D K ≤ 3 * dim (cut T K) D ∧
    (2 * cost P Q D K = 3 * dim (cut T K) D →
      D.length = 3 ∧ ∀ f, P f → ∀ g, Q g → ip D f g = 0) := by
  obtain ⟨u,v⟩ := pairCharge d c.zero
  have h (f) (p : cut P K f) (g) (q : cut Q K g) := u f p g q.1
  have le : cost P Q D K ≤ D.length := orth c.nd h
  have r := c.rank
  have n : 2 ≤ D.length := by
    have := c.pos
    match D with
    | [] => simp at this
    | [i] =>
      obtain ⟨f,p,e⟩ := live i (by simp)
      have := c.zero f p
      simp [wt,total,e] at this
    | _::_::_ => simp
  by_cases zero : ∀ f, P f → ∀ g, Q g → ip D f g = 0
  · have big : 3 ≤ D.length := by
      match D with
      | [] | [_] => simp at n
      | [i,j] =>
        have ne : i ≠ j := by simpa using c.nd
        obtain ⟨f,g,p,q,w⟩ := d.separates i (s (by simp)) j (s (by simp)) ne
        have := zero f p g q
        unfold times at w
        cases e : (f i && g i) <;> cases a : (f j && g j) <;> simp [ip,total,e,a] at w this
      | _::_::_::_ => simp
    exact ⟨by omega,fun e => ⟨by omega,zero⟩⟩
  have ex : ∃ f g, P f ∧ Q g ∧ ip D f g = 1 := by
    apply Classical.byContradiction;intro no
    apply zero;intro f p g q
    have ne : ip D f g ≠ 1 := fun e => no ⟨f,g,p,q,e⟩
    unfold ip at *;omega
  obtain ⟨f,g,p,q,w⟩ := ex
  have lt : cost P Q D K < D.length := strictOrth c.nd h (v f p) (fun a b => u a b g q) w
  exact ⟨by omega,fun e => by omega⟩


theorem stepCost (d : Data I P Q T) (s : D ⊆ I) (c : Circuit (cut T K) D)
    (live : ∀ i ∈ D, Live (cut T K) i)
    (ih : 2 * cost P Q I (K ++ D) ≤ 3 * dim (cut T (K ++ D)) I) :
    2 * cost P Q I K ≤ 3 * dim (cut T K) I ∧
    (2 * cost P Q I K = 3 * dim (cut T K) I →
      D.length = 3 ∧ ∀ f, P f → ∀ g, Q g → ip D f g = 0) := by
  obtain ⟨le,eq⟩ := circuitCost d s c live
  have t := cutDim (cut T K) s
  have p := subDim (cut P K) I D
  have q := subDim (cut Q K) I D
  rw [cutCut] at t p q
  unfold cost at *
  exact ⟨by omega,fun h => eq (by omega)⟩

theorem liveCircuit (d : Data I P Q T) (K : List α) (pos : 0 < dim (cut T K) I) :
    ∃ D, D ⊆ I ∧ Circuit (cut T K) D ∧ ∀ i ∈ D, Live (cut T K) i := by
  classical
  let L := I.filter fun i => decide (Live (cut T K) i)
  have ex : ∃ i ∈ I, Live (cut T K) i := by
    apply Classical.byContradiction;intro no
    have e : dim (cut T K) I = 0 := offDim (fun f p i m =>
      Bool.eq_false_iff.mpr (fun k => no ⟨i,m,f,p,k⟩))
    omega
  obtain ⟨i,mi,v⟩ := ex
  have m : i ∈ L := List.mem_filter.mpr ⟨mi,by simp [v]⟩
  have nd : L.Nodup := d.nd.sublist List.filter_sublist
  have no : ¬ Realizes (cut T K) L (delta i) := by
    rintro ⟨f,p,e⟩
    have h : wt I f = total I (fun j => (decide (j = i)).toNat) := by
      apply totalEq;intro j mj
      by_cases a : Live (cut T K) j
      · rw [e j (List.mem_filter.mpr ⟨mj,by simp [a]⟩)];rfl
      have ne : j ≠ i := fun t => a (t.symm ▸ v)
      have z : f j = false := Bool.eq_false_iff.mpr (fun t => a ⟨f,p,t⟩)
      simp [ne,z]
    have := d.even f p.1
    rw [h,countOne I d.nd i] at this;simp [mi] at this
  obtain ⟨D,s,c,_⟩ := findCircuit nd no
  exact ⟨D,fun j mj => (List.mem_filter.mp (s mj)).1,c,
    fun j mj => of_decide_eq_true (List.mem_filter.mp (s mj)).2⟩

theorem tensorWeak (d : Data I P Q T) (K : List α) :
    2 * cost P Q I K ≤ 3 * dim (cut T K) I := by
  by_cases z : dim (cut T K) I = 0
  · have off (t) (p : cut T K t) : Off I t := by
      obtain ⟨J,b⟩ := basis (cut T K) I
      have h := List.length_eq_zero_iff.mp (b.size.symm.trans z)
      subst J;exact b.ctrl t p (by simp [Off])
    have e : dim (cut P K) I = 0 := by
      apply offDim;intro f p i mi
      obtain ⟨g,q,t⟩ := d.right i mi
      have h := off _ ⟨d.mul f p.1 g q,fun j m => by simp [times,p.2 j m]⟩ i mi
      simpa [times,t] using h
    have a : dim (cut Q K) I = 0 := by
      apply offDim;intro g q i mi
      obtain ⟨f,p,t⟩ := d.left i mi
      have h := off _ ⟨d.mul f p g q.1,fun j m => by simp [times,q.2 j m]⟩ i mi
      simpa [times,t] using h
    simp [cost,a,e]
  obtain ⟨D,s,c,v⟩ := liveCircuit d K (by omega)
  have dec : dim (cut T (K ++ D)) I < dim (cut T K) I := by
    have h := cutDim (cut T K) s
    rw [cutCut] at h
    obtain ⟨i,mi⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp c.pos)
    obtain ⟨f,p,t⟩ := v i mi
    have b : Free (cut T K) [i] := Free.extend ⟨by simp,by simp⟩ p t (by simp [Off])
    have a := lower b (show [i] ⊆ D by simpa)
    simp at a;omega
  exact (stepCost d s c v (tensorWeak d (K ++ D))).1
termination_by dim (cut T K) I
#print axioms tensorWeak

theorem equalityCircuit (d : Data I P Q T)
    (eq : 2 * cost P Q I K = 3 * dim (cut T K) I)
    (s : D ⊆ I) (c : Circuit (cut T K) D) (v : ∀ i ∈ D, Live (cut T K) i) :
    D.length = 3 ∧ (∀ f, P f → ∀ g, Q g → ip D f g = 0) ∧
    2 * cost P Q I (K ++ D) = 3 * dim (cut T (K ++ D)) I := by
  obtain ⟨le,t⟩ := circuitCost d s c v
  have b := tensorWeak d (K ++ D)
  have cutT := cutDim (cut T K) s
  have p := subDim (cut P K) I D
  have q := subDim (cut Q K) I D
  rw [cutCut] at cutT p q
  unfold cost at *
  obtain ⟨l,h⟩ := t (by omega)
  exact ⟨l,h,by omega⟩

theorem afterTriple (d : Data I P Q T)
    (eq : 2 * cost P Q I [] = 3 * dim (cut T []) I)
    (s : D ⊆ I) (c : Circuit T D) (l : D.length = 3)
    {i : α} (mi : i ∈ I) (ni : i ∉ D) : Live (cut T D) i := by
  apply Classical.byContradiction;intro no
  have nd := List.nodup_cons.mpr (And.intro ni c.nd)
  have n : ¬ Realizes T (i::D) (delta i) := by
    rintro ⟨f,p,e⟩
    apply no;refine ⟨f,⟨p,?_⟩,by simp [e i (by simp),delta]⟩
    intro j m
    have ne : j ≠ i := fun h => ni (h ▸ m)
    simp [e j (List.mem_cons_of_mem _ m),delta,ne]
  obtain ⟨E,t,b,w⟩ := findCircuit nd n
  have sub : E ⊆ I := by
    intro j m;rcases List.mem_cons.mp (t m) with rfl|a
    · exact mi
    exact s a
  have k := equalityCircuit d eq sub (by rw [cutEmpty];exact b)
    (by rw [cutEmpty];exact fun _ m => d.live (sub m))
  let F := (i::D).filter (fun j => decide (j ∉ E))
  have len : (i::D).length = E.length + F.length := by
    simpa [constantSum,F] using diffSum nd b.nd t (fun _ => 1)
  have lenE := k.1
  rw [List.length_cons] at len
  have en : i ∈ E := by
    apply Classical.byContradiction;intro h
    have a : wt E (delta i) = 0 := by
      unfold wt;rw [totalEq (g := fun _ => 0) (by
        intro j mj;have ne : j ≠ i := fun q => h (q ▸ mj);simp [delta,ne]),constantSum,Nat.mul_zero]
    omega
  obtain ⟨j,fj⟩ := List.length_eq_one_iff.mp (show F.length = 1 by omega)
  have m : j ∈ F := by rw [fj];simp
  obtain ⟨a,nj⟩ := List.mem_filter.mp m
  have ne : i ≠ j := by intro h;subst j;simp [en] at nj
  obtain ⟨u,v,p,q,sep⟩ := d.separates i mi j (s ((List.mem_cons.mp a).resolve_left (Ne.symm ne))) ne
  let f := times u v
  have pf : T f := d.mul _ p _ q
  have e : (f i).toNat + wt D f = wt E f + wt F f :=
    diffSum nd b.nd t (fun j => (f j).toNat)
  rw [fj] at e
  have := c.zero f pf
  have := b.zero f pf
  change f i ≠ f j at sep
  change (f i).toNat + wt D f = wt E f + ((f j).toNat + 0) at e
  cases h : f i <;> cases g : f j <;> simp [h,g] at e sep <;> omega



theorem tensorStrict (d : Data I P Q T) (pos : 0 < I.length) :
    2 * (dim P I + dim Q I) < 3 * dim T I := by
  have b := tensorWeak d []
  apply Nat.lt_of_not_ge;intro le
  have eq : 2 * cost P Q I [] = 3 * dim (cut T []) I := by
    unfold cost at *;simp only [cutEmpty] at *;omega
  have tpos : 0 < dim (cut T []) I := by
    obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp pos)
    obtain ⟨f,p,e⟩ := d.live m
    have h : Free T [i] := Free.extend ⟨by simp,by simp⟩ p e (by simp [Off])
    rw [cutEmpty];exact lower h (by simpa)
  obtain ⟨D,s,c,alive⟩ := liveCircuit d [] tpos
  obtain ⟨l,_,eqD⟩ := equalityCircuit d eq s c alive
  rw [List.nil_append] at eqD
  rw [cutEmpty] at c
  obtain ⟨i,mi⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp c.pos)
  obtain ⟨u,p,ui⟩ := d.left _ (s mi)
  obtain ⟨v,q,vi⟩ := d.right _ (s mi)
  let L := I.filter fun j => decide (j ∉ D)
  have no : ¬ Realizes (cut T D) L (times u v) := by
    rintro ⟨w,r,h⟩
    let f := plus (times u v) w
    have pf : T f := T.add (d.mul _ p _ q) r.1
    have fi : f i = true := by simp [f,plus,times,ui,vi,r.2 i mi]
    let B := I.filter f
    have mb : i ∈ B := List.mem_filter.mpr ⟨s mi,fi⟩
    have sub : B ⊆ D := by
      intro j m
      obtain ⟨jI,t⟩ := List.mem_filter.mp m
      apply Classical.byContradiction;intro n
      have e := h j (List.mem_filter.mpr ⟨jI,by simp [n]⟩)
      simp [f,plus,e] at t
    have nd : B.Nodup := d.nd.sublist List.filter_sublist
    have len : B.length = 2 := by
      have a := sizeMono B D nd sub
      have b := d.even f pf
      have w : B.length = wt I f := filterSum I f
      have := List.length_pos_of_mem mb;omega
    have ex : ∃ j, B.Perm [i,j] := by
      obtain ⟨j,e⟩ := List.length_eq_one_iff.mp (show (B.erase i).length = 1 by
        rw [List.length_erase_of_mem mb,len])
      exact ⟨j,by rw [← e];exact List.perm_cons_erase mb⟩
    obtain ⟨j,e⟩ := ex
    have ne : i ≠ j := by simpa using e.nodup_iff.mp nd
    have mj : j ∈ B := e.mem_iff.mpr (by simp)
    obtain ⟨a,b,pa,pb,k⟩ := d.separates i (s mi) j (s (sub mj)) ne
    have same (g) (hg : ip I f g = 0) : g i = g j := by
      unfold ip at hg
      rw [← crossFilter I f g,Local12.permTotal e] at hg
      cases h1 : g i <;> cases h2 : g j <;> simp [total,h1,h2] at hg ⊢
    exact k (by rw [times,times,same a ((d.ortho f pf).1 a pa),same b ((d.ortho f pf).2 b pb)])
  obtain ⟨B,m,h,w⟩ := findCircuit (show L.Nodup from d.nd.sublist List.filter_sublist) no
  have a := equalityCircuit d eqD (D := B) (fun _ z => (List.mem_filter.mp (m z)).1) h
    (fun j z => afterTriple d eq s c l (List.mem_filter.mp (m z)).1
      (of_decide_eq_true (List.mem_filter.mp (m z)).2))
  have z : wt B (times u v) % 2 = 0 := a.2.1 u p v q
  omega
#print axioms tensorStrict
end PC90318.Graph.Pivots
