import End67
namespace PC90318.Graph.Pivots
open Walsh
variable {α : Type}

structure Space (α : Type) where
  mem : Vec α → Prop
  zero : mem zeroV
  add : ∀ {u v}, mem u → mem v → mem (plus u v)

instance : CoeFun (Space α) (fun _ => Vec α → Prop) := ⟨Space.mem⟩
variable {P Q : Space α} {I J K : List α}

def Off (I : List α) (u : Vec α) := ∀ i ∈ I, u i = false

def cut (P : Space α) (I : List α) : Space α where
  mem u := P u ∧ Off I u
  zero := ⟨P.zero,fun _ _ => rfl⟩
  add := by
    intro u v h k
    exact ⟨P.add h.1 k.1,fun i m => by simp [plus,h.2 i m,k.2 i m]⟩

def Free (P : Space α) (J : List α) :=
  J.Nodup ∧ ∀ i ∈ J, ∃ f, P f ∧ f i = true ∧ ∀ j ∈ J, i ≠ j → f j = false
def Controls (P : Space α) (I J : List α) := ∀ f, P f → Off J f → Off I f
structure Base (P : Space α) (I J : List α) : Prop where
  sub : J ⊆ I
  free : Free P J
  ctrl : Controls P I J

theorem Free.extend (h : Free P J) {a : α} {f} (pf : P f) (onA : f a)
    (off : Off J f) : Free P (a::J) := by
  have n : a ∉ J := fun m => by have := off a m;simp [onA] at this
  refine ⟨List.nodup_cons.mpr ⟨n,h.1⟩,?_⟩
  intro i mi
  rcases List.mem_cons.mp mi with rfl|m
  · exact ⟨f,pf,onA,fun j mj ne => off j ((List.mem_cons.mp mj).resolve_left (Ne.symm ne))⟩
  obtain ⟨g,pg,gi,z⟩ := h.2 i m
  cases t : g a with
  | false =>
    refine ⟨g,pg,gi,?_⟩
    intro j mj ne;rcases List.mem_cons.mp mj with rfl|u
    · exact t
    exact z j u ne
  | true =>
    refine ⟨plus g f,P.add pg pf,by simp [plus,gi,off i m],?_⟩
    intro j mj ne;rcases List.mem_cons.mp mj with rfl|u
    · simp [plus,t,onA]
    simp [plus,z j u ne,off j u]

theorem basis (P : Space α) (I : List α) : ∃ J, Base P I J := by
  induction I with
  | nil => exact ⟨[],List.Subset.refl _,⟨by simp,by simp⟩,fun _ _ _ _ h => by simp at h⟩
  | cons a I ih =>
    obtain ⟨J,b⟩ := ih
    by_cases h : ∃ f, P f ∧ f a ∧ Off J f
    · obtain ⟨f,p,t,u⟩ := h
      refine ⟨a::J,List.cons_subset_cons a b.sub,b.free.extend p t u,?_⟩
      intro g pg z i mi;rcases List.mem_cons.mp mi with rfl|m
      · exact z _ (by simp)
      exact b.ctrl g pg (fun j mj => z j (List.mem_cons_of_mem _ mj)) i m
    refine ⟨J,fun _ m => List.mem_cons_of_mem _ (b.sub m),b.free,?_⟩
    intro g pg z i mi;rcases List.mem_cons.mp mi with rfl|m
    · exact Bool.eq_false_iff.mpr (fun k => h ⟨g,pg,k,z⟩)
    exact b.ctrl g pg z i m

theorem bound (h : Free P J) (sub : J ⊆ I) (c : Controls P I K) : J.length ≤ K.length := by
  classical
  induction J generalizing P K with
  | nil => simp
  | cons i J ih =>
    obtain ⟨f,p,fi,z⟩ := h.2 i (by simp)
    have ex : ∃ k ∈ K, f k := by
      apply Classical.byContradiction;intro no
      have := c f p (fun k m => Bool.eq_false_iff.mpr (fun e => no ⟨k,m,e⟩)) i (sub (by simp))
      simp [fi] at this
    obtain ⟨k,mk,fk⟩ := ex
    have e : Free (cut P [k]) J := by
      refine ⟨(List.nodup_cons.mp h.1).2,?_⟩
      intro j mj
      have a (v) (mv : v ∈ J) : f v = false :=
        z v (List.mem_cons_of_mem _ mv) (fun eq => (List.nodup_cons.mp h.1).1 (eq.symm ▸ mv))
      obtain ⟨g,q,t,u⟩ := h.2 j (List.mem_cons_of_mem _ mj)
      cases w : g k with
      | false => exact ⟨g,⟨q,by simp [Off,w]⟩,t,fun v mv => u v (List.mem_cons_of_mem _ mv)⟩
      | true =>
        refine ⟨plus g f,⟨P.add q p,by simp [Off,plus,w,fk]⟩,by simp [plus,t,a j mj],?_⟩
        intro v mv ne;simp [plus,a v mv,u v (List.mem_cons_of_mem _ mv) ne]
    have t : Controls (cut P [k]) I (K.erase k) := by
      intro g q u;apply c g q.1
      intro v mv;by_cases eq : v = k
      · subst v;exact q.2 k (by simp)
      exact u v ((List.mem_erase_of_ne eq).mpr mv)
    have := ih e (fun j m => sub (List.mem_cons_of_mem _ m)) t
    rw [List.length_erase_of_mem mk] at this
    have := List.length_pos_of_mem mk
    simp;omega


noncomputable def dim (P : Space α) (I : List α) := (basis P I).choose.length

theorem upper (c : Controls P I J) : dim P I ≤ J.length :=
  bound (basis P I).choose_spec.free (basis P I).choose_spec.sub c
theorem lower (h : Free P J) (sub : J ⊆ I) : J.length ≤ dim P I :=
  bound h sub (basis P I).choose_spec.ctrl
theorem Base.size (h : Base P I J) : dim P I = J.length :=
  Nat.le_antisymm (upper h.ctrl) (lower h.free h.sub)

theorem subDim (P : Space α) (I J : List α) :
    dim P I ≤ dim P J + dim (cut P J) I := by
  obtain ⟨A,a⟩ := basis P J
  obtain ⟨B,b⟩ := basis (cut P J) I
  rw [a.size,b.size,← List.length_append]
  apply upper;intro u p z
  exact b.ctrl u ⟨p,a.ctrl u p (fun i m => z i (List.mem_append_left _ m))⟩
    (fun i m => z i (List.mem_append_right _ m))

theorem Free.choose (h : Free P J) (f : Vec α) : ∃ g, P g ∧ ∀ i ∈ J, g i = f i := by
  suffices ∀ K ⊆ J, ∃ g, P g ∧ ∀ i ∈ K, g i = f i from this J (List.Subset.refl _)
  intro K
  induction K with
  | nil => exact fun _ => ⟨zeroV,P.zero,by simp⟩
  | cons a K ih =>
    intro sub
    obtain ⟨g,p,e⟩ := ih (fun i m => sub (List.mem_cons_of_mem _ m))
    by_cases t : g a = f a
    · exact ⟨g,p,by simpa using And.intro t e⟩
    obtain ⟨u,q,w,z⟩ := h.2 a (sub (by simp))
    refine ⟨plus g u,P.add p q,?_⟩
    intro i mi;by_cases eq : a = i
    · subst i;cases r : g a <;> cases s : f a <;> simp [r,s,w,plus] at t ⊢
    simp [plus,z i (sub mi) eq,e i ((List.mem_cons.mp mi).resolve_left (Ne.symm eq))]

theorem cutDim (P : Space α) (sub : J ⊆ I) :
    dim P J + dim (cut P J) I ≤ dim P I := by
  obtain ⟨A,a⟩ := basis P J
  obtain ⟨B,b⟩ := basis (cut P J) I
  rw [a.size,b.size,← List.length_append]
  refine lower (J := A ++ B) ?_ (List.append_subset.mpr ⟨fun _ m => sub (a.sub m),b.sub⟩)
  have no (i) (mi : i ∈ B) : i ∉ J := by
    obtain ⟨f,p,e,_⟩ := b.free.2 i mi
    intro m;have := p.2 i m;simp [e] at this
  refine ⟨List.pairwise_append.mpr ⟨a.free.1,b.free.1,fun i ma j mb eq => no j mb (eq ▸ a.sub ma)⟩,?_⟩
  intro i m;rcases List.mem_append.mp m with ma|mb
  · obtain ⟨f,p,e,z⟩ := a.free.2 i ma
    obtain ⟨g,q,t⟩ := b.free.choose f
    refine ⟨plus f g,P.add p q.1,by simp [plus,e,q.2 i (a.sub ma)],?_⟩
    intro j mj ne
    rcases List.mem_append.mp mj with ja|jb
    · simp [plus,z j ja ne,q.2 j (a.sub ja)]
    simp [plus,t j jb]
  obtain ⟨g,q,t,z⟩ := b.free.2 i mb
  refine ⟨g,q.1,t,?_⟩
  intro j mj ne;rcases List.mem_append.mp mj with ja|jb
  · exact q.2 j (a.sub ja)
  exact z j jb ne

theorem offDim (h : ∀ f, P f → Off I f) : dim P I = 0 :=
  Nat.eq_zero_of_le_zero (upper (J := []) (fun f p _ => h f p))

theorem flagSpace [DecidableEq α] (nd : I.Nodup) (P : Space α) :
    ∃ B, Flag I B ∧ B.length = dim P I ∧ ∀ p ∈ B, P p.1 := by
  classical
  obtain ⟨J,b⟩ := basis P I
  have ex (i) : ∃ f, i ∈ J → P f ∧ f i = true ∧ ∀ j ∈ J, i ≠ j → f j = false := by
    by_cases m : i ∈ J
    · obtain ⟨f,h⟩ := b.free.2 i m;exact ⟨f,fun _ => h⟩
    exact ⟨zeroV,by simp [m]⟩
  let f := fun i => (ex i).choose
  have e := fun i m => (ex i).choose_spec m
  refine ⟨_,flagDual b.free.1 f delta ?_,by simp [b.size],?_⟩
  · intro i mi j mj;rw [symIP,atDelta nd (b.sub mj)]
    by_cases h : i = j
    · subst j;simp [f,(e i mi).2.1]
    simp [f,h,(e i mi).2.2 j mj h]
  · intro p mp;obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mp;exact (e i mi).1


theorem flipFlag {B : List (Vec α × Vec α)} (h : Flag I B) :
    Flag I (B.reverse.map Prod.swap) := by
  induction B with
  | nil => trivial
  | cons p B ih =>
    obtain ⟨d,o,t⟩ := h
    rw [List.reverse_cons,List.map_append,List.map_singleton]
    apply triJoin (ih t)
    · exact ⟨(symIP _ _ _).trans d,by simp,trivial⟩
    intro x mx y my
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mx
    obtain rfl := List.mem_singleton.mp my
    exact (symIP _ _ _).trans (o q (List.mem_reverse.mp mq))

theorem orth [DecidableEq α] (nd : I.Nodup)
    (h : ∀ f, P f → ∀ g, Q g → ip I f g = 0) : dim P I + dim Q I ≤ I.length := by
  obtain ⟨A,a,l,p⟩ := flagSpace nd P
  obtain ⟨B,b,r,q⟩ := flagSpace nd Q
  have t := triBound nd (triJoin a (flipFlag b) (by
    intro x mx y my
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp my
    exact h _ (p x mx) _ (q z (List.mem_reverse.mp mz))))
  simpa [l,r] using t

theorem strictOrth [DecidableEq α] (nd : I.Nodup)
    (h : ∀ f, P f → ∀ g, Q g → ip I f g = 0)
    {u v : Vec α} (hu : ∀ g, Q g → ip I u g = 0) (hv : ∀ f, P f → ip I f v = 0)
    (one : ip I u v = 1) : dim P I + dim Q I < I.length := by
  obtain ⟨A,a,l,p⟩ := flagSpace nd P
  obtain ⟨B,b,r,q⟩ := flagSpace nd Q
  have w : Flag I ((u,v)::(B.reverse.map Prod.swap)) := by
    refine ⟨one,?_,flipFlag b⟩
    intro y my;obtain ⟨z,mz,rfl⟩ := List.mem_map.mp my
    exact hu _ (q z (List.mem_reverse.mp mz))
  have t := triBound nd (triJoin a w (by
    intro x mx y my
    rcases List.mem_cons.mp my with rfl|m
    · exact hv _ (p x mx)
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    exact h _ (p x mx) _ (q z (List.mem_reverse.mp mz))))
  simp [l,r] at t;omega

#print axioms strictOrth
end PC90318.Graph.Pivots
