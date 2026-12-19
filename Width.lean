import Five

namespace PC90318.Graph
open Walsh
variable {α : Type} (G : Graph α) [DecidableEq α]

-- Repeated labels cancel in pairs. This permits concatenation of block lists.
structure OddCut (x : α) (R : List α) : Prop where
  inside : R ⊆ G.nbrs x
  odd : R.length % 2 = 1
  vanishes : ∀ i ∈ G.nbrs x, G.hits R i % 2 = 0

def selected (x : α) (R : List α) :=
  (G.exterior x).filter (mix G.adj R)

def multiplicity (R : List α) (i : α) :=
  total R (fun y => (decide (y = i)).toNat)

theorem blockCut (flat : G.Flat) {x a : α} (ha : G.adj x a) :
    G.OddCut x (G.block x a) :=
  ⟨fun _ h => (List.mem_filter.mp h).1,G.blockOdd flat x a ha,G.blockZero flat ha⟩

omit [DecidableEq α] in
theorem mergeCuts {x : α} {R S T : List α} (r : G.OddCut x R)
    (s : G.OddCut x S) (t : G.OddCut x T) : G.OddCut x (R ++ S ++ T) := by
  constructor
  · intro i m
    simp only [List.mem_append] at m
    rcases m with (m|m)|m
    · exact r.inside m
    · exact s.inside m
    · exact t.inside m
  · rw [List.length_append,List.length_append]
    have := r.odd;have := s.odd;have := t.odd;omega
  · intro i m
    have := r.vanishes i m
    have := s.vanishes i m
    have := t.vanishes i m
    unfold hits at *
    rw [totalAppend,totalAppend];omega

theorem selectedSplit {x : α} {R : List α} (r : G.OddCut x R) (f : α → Nat) :
    total G.V (fun b => if mix G.adj R b then f b else 0) =
      f x + total (G.selected x R) f := by
  have yes : mix G.adj R x = true := by
    have e := mixEval G.adj R x
    change _ = G.hits R x % 2 at e
    rw [G.hitsSelf x R r.inside,r.odd] at e
    simpa using e
  have ex (b) (ne : b ≠ x) (hb : mix G.adj R b) : G.ext x b := by
    have h : G.hits R b % 2 = 1 := by rw [← show (mix G.adj R b).toNat = G.hits R b % 2 from mixEval G.adj R b,hb];rfl
    have nb : G.adj x b = false := by
      cases p : G.adj x b with
      | false => rfl
      | true => rw [r.vanishes b (G.memNbr.mpr p)] at h; contradiction
    obtain ⟨i,mi,ib⟩ := G.hitsPos.mp (show 0 < G.hits R b by omega)
    refine ⟨ne,nb,?_⟩
    rw [← G.hitsNbr];exact G.hitsPos.mpr ⟨i,r.inside mi,ib⟩
  rw [splitPoint G.V x G.unique (G.complete x),yes,if_pos rfl,selected,
    sumFiltered,exterior,sumFiltered,sumFiltered]
  congr 1
  apply totalEq;intro b _
  cases h : mix G.adj R b with
  | false => simp
  | true =>
    by_cases ne : b = x
    · subst b;simp
    have e := ex b ne h
    simp [ne,e.2.1,e.2.2]



theorem cutProduct {x : α} {R : List α} (r : G.OddCut x R) (f : Vec α) :
    ip G.V (mix G.adj R) f = ((f x).toNat + wt (G.selected x R) f) % 2 := by
  have h := G.selectedSplit r (fun b => (f b).toNat)
  unfold ip wt
  rw [← h]
  congr 1;apply totalEq;intro b _
  cases mix G.adj R b <;> simp

theorem rowsOrth (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (a b : α) : ip G.V (G.adj a) (G.adj b) = 0 := by
  by_cases h : a = b
  · subst b
    have m := G.degreeFour flat conn odd a
    rw [G.degTotal] at m
    simp only [ip,Bool.and_self];omega
  exact flat.1 _ _ h

theorem cutResidue (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x : α} {R : List α} (r : G.OddCut x R) :
    ((G.selected x R).length + 1) % 4 = 0 := by
  have h : wt G.V (mix G.adj R) % 4 = 0 := by
    apply spanFour G.V (G.V.map G.adj)
    · intro u mu v mv
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mu
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp mv
      exact G.rowsOrth flat conn odd i j
    · intro v mv
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mv
      have m := G.degreeFour flat conn odd i
      rwa [G.degTotal] at m
    · exact mixIn _ _ _ (fun j _ => .row (List.mem_map.mpr ⟨j,G.complete j,rfl⟩))
  have s := G.selectedSplit r (fun _ => 1)
  simp only [constantSum,Nat.mul_one] at s
  have e : wt G.V (mix G.adj R) = 1 + (G.selected x R).length := by
    rw [← s]
    apply totalEq;intro i _
    cases mix G.adj R i <;> rfl
  omega

theorem cutRow (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x i : α} {R : List α} (r : G.OddCut x R) (hi : G.adj x i) :
    wt (G.selected x R) (G.adj i) % 2 = 1 := by
  have h := G.cutProduct r (G.adj i)
  rw [mixIP,G.sym i x,hi] at h
  simp only [G.rowsOrth flat conn odd,constantSum,Nat.mul_zero,Bool.toNat_true] at h
  omega

theorem cutGram (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x i j : α} {R : List α} (r : G.OddCut x R) (hi : G.adj x i) (hj : G.adj x j) :
    ip (G.selected x R) (G.adj i) (G.adj j) =
    ((decide (i = j)).toNat + multiplicity R i + multiplicity R j) % 2 := by
  by_cases eq : i = j
  · subst j
    have h := G.cutRow flat conn odd r hi
    simp only [ip,Bool.and_self,decide_true,Bool.toNat_true]
    unfold wt at h;omega
  have s := G.cutProduct r (G.meet i j)
  rw [mixIP] at s
  have e : total R (fun y => ip G.V (G.adj y) (G.meet i j)) +
      multiplicity R i + multiplicity R j = R.length := by
    unfold multiplicity
    rw [← total_add,← total_add]
    refine Eq.trans (totalEq (g := fun _ => 1) ?_) (by simp [constantSum])
    intro y my
    rw [G.pattern flat hi hj (G.memNbr.mp (r.inside my)) (Ne.symm eq)]
    by_cases h : y = i
    · subst y;simp [eq]
    by_cases k : y = j <;> simp [h,k,Ne.symm eq]
  have ix : G.adj i x := by rw [G.sym];exact hi
  have jx : G.adj j x := by rw [G.sym];exact hj
  change _ = ((G.adj i x && G.adj j x).toNat + total (G.selected x R)
      (fun z => (G.adj i z && G.adj j z).toNat)) % 2 at s
  rw [ix,jx] at s
  have := r.odd
  simp only [ip,eq,decide_false,Bool.toNat_false]
  simp only [Bool.and_self,Bool.toNat_true] at s
  omega


def dualRow (R : List α) (a i : α) : Vec α :=
  fun z => (G.adj i z ^^ G.adj a z) ^^ decide ((multiplicity R i + multiplicity R a) % 2 = 1)

theorem cutDual (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a i j : α} {R : List α} (r : G.OddCut x R) (ha : G.adj x a)
    (hi : G.adj x i) (hj : G.adj x j) (ne : a ≠ j) :
    ip (G.selected x R) (G.dualRow R a i) (G.adj j) = (decide (i = j)).toNat := by
  unfold dualRow
  rw [ipAdd,ipAdd,G.cutGram flat conn odd r hi hj,G.cutGram flat conn odd r ha hj]
  have h := G.cutRow flat conn odd r hj
  unfold wt at h
  by_cases k : (multiplicity R i + multiplicity R a) % 2 = 1 <;>
    cases e : decide (i = j) <;> simp [ne,k,ip,constantSum] <;> omega

theorem width (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x : α} {R : List α} (r : G.OddCut x R) :
    G.deg x ≤ (G.selected x R).length + 1 ∧
    ((G.selected x R).length + 1) % 4 = 0 := by
  refine ⟨?_,G.cutResidue flat conn odd r⟩
  by_cases h : G.nbrs x = []
  · simp [deg,h]
  obtain ⟨a,ma⟩ := List.exists_mem_of_ne_nil _ h
  unfold deg
  rw [removeLength _ a (G.nbrUnique x) ma,Nat.add_comm 1]
  apply Nat.add_le_add_right
  apply dualBound _ _ ((G.nbrUnique x).sublist List.filter_sublist) (G.dualRow R a) G.adj
  intro i mi j mj
  obtain ⟨nj,n⟩ := List.mem_filter.mp mj
  exact G.cutDual flat conn odd r (G.memNbr.mp ma) (G.memNbr.mp (List.mem_filter.mp mi).1)
    (G.memNbr.mp nj) (by intro e;subst j;simp at n)

#print axioms cutGram
#print axioms width


theorem cutMixRow (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x : α} {R S : List α} (r : G.OddCut x R) (s : G.OddCut x S) :
    wt (G.selected x R) (mix G.adj S) % 2 = 1 := by
  have t := mixIP G.adj S (G.selected x R) (fun _ => true)
  have e : total S (fun i => ip (G.selected x R) (G.adj i) (fun _ => true)) =
      total S (fun _ => 1) := by
    apply totalEq;intro i mi
    simp only [ip,Bool.and_true]
    exact G.cutRow flat conn odd r (G.memNbr.mp (s.inside mi))
  rw [e,constantSum,Nat.mul_one,s.odd] at t
  simpa only [ip,Bool.and_true,wt] using t

theorem disjointCutGram (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x : α} {R S T : List α} (r : G.OddCut x R) (s : G.OddCut x S) (t : G.OddCut x T)
    (rs : ∀ i ∈ S, i ∉ R) (rt : ∀ i ∈ T, i ∉ R) (st : ∀ i ∈ S, i ∉ T) :
    ip (G.selected x R) (mix G.adj S) (mix G.adj T) = 0 := by
  have z (i) (ni : i ∉ R) : multiplicity R i = 0 := by
    unfold multiplicity
    rw [totalEq (g := fun _ => 0) (by
      intro j mj
      have ne : j ≠ i := by intro h;subst j;contradiction
      simp [ne]),constantSum,Nat.mul_zero]
  rw [mixIP]
  apply sumEven;intro i mi
  rw [symIP,mixIP]
  have e : total T (fun j => ip (G.selected x R) (G.adj j) (G.adj i)) =
      total T (fun _ => 0) := by
    apply totalEq;intro j mj
    have ne : j ≠ i := by intro h;subst j;exact st i mi mj
    rw [G.cutGram flat conn odd r (G.memNbr.mp (t.inside mj)) (G.memNbr.mp (s.inside mi)),
      z i (rs i mi),z j (rt j mj)]
    simp [ne]
  rw [e,constantSum,Nat.mul_zero]

theorem missesTwo (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x : α} {R S T : List α} (r : G.OddCut x R) (s : G.OddCut x S) (t : G.OddCut x T)
    (rs : ∀ i ∈ S, i ∉ R) (rt : ∀ i ∈ T, i ∉ R) (st : ∀ i ∈ S, i ∉ T) :
    ∃ b ∈ G.selected x R, mix G.adj S b = false ∧ mix G.adj T b = false := by
  apply Classical.byContradiction;intro no
  let L := G.selected x R
  let u := mix G.adj S
  let v := mix G.adj T
  have e : wt L u + wt L v = total L (fun _ => 1) +
      total L (fun b => (u b && v b).toNat) := by
    unfold wt
    rw [← total_add,← total_add]
    apply totalEq;intro b mb
    cases h : u b <;> cases k : v b <;> try rfl
    exact False.elim (no ⟨b,mb,h,k⟩)
  rw [constantSum,Nat.mul_one] at e
  have p : ip L u v = 0 := G.disjointCutGram flat conn odd r s t rs rt st
  have a : wt L u % 2 = 1 := G.cutMixRow flat conn odd r s
  have b : wt L v % 2 = 1 := G.cutMixRow flat conn odd r t
  have c : (L.length + 1) % 4 = 0 := G.cutResidue flat conn odd r
  unfold ip at p;omega

#print axioms missesTwo


end PC90318.Graph
