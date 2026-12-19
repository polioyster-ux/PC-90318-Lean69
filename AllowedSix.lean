import PackTest
namespace PC90318.Graph
open Walsh Local12 SixMasks
open Local12.Fast
variable {α : Type} {G : Graph α} [DecidableEq α] {x a b : α} {U V W Q : List α}
set_option linter.unusedSectionVars false

def strings6 (G : Graph α) (x : α) (U V W Q : List α) :=
  G.list6 x U ++ G.list6 x V ++ G.list6 x W ++ G.list6 x Q
def singles6 (G : Graph α) (x : α) (U V W Q : List α) :=
  allSix.filter (fun z => SixMasks.odd z && ok (G.strings6 x U V W Q) z)
def joints6 (G : Graph α) (x : α) (U V W Q : List α) :=
  allSix.filter (allowedBoth (G.list6 x U) (G.list6 x V) (G.list6 x W) (G.list6 x Q))
def rares6 (G : Graph α) (x : α) (Q : List α) :=
  labels.filter fun i => (row (G.list6 x Q) i).length == 1
theorem stringsPerm : (G.strings6 x U V W Q).Perm (G.word6 x (U++V++W++Q)) := by
  simpa only [strings6,word6,List.map_append] using (((listPerm (G := G) (x := x) U).append
    (listPerm V)).append (listPerm W)).append (listPerm Q)
namespace Ten
variable (p : G.Ten x a b)
include p

theorem singleFacts {d} (md : d ∈ G.side x b a) :
    G.ext x d ∧ G.hits (G.block x b) d = 0 ∧ G.hits (G.block x a) d % 2 = 1 ∧
    G.hits (G.inactive x) d % 2 = 1 := by
  obtain ⟨m,h⟩ := List.mem_filter.mp md
  obtain ⟨ec,z⟩ := List.mem_filter.mp m
  have e := G.memExt.mp ec
  have t := of_decide_eq_true z
  have u : G.hits (G.block x a) d % 2 = 1 := by unfold hits;rw [← mixEval,h];rfl
  have := G.loadSumPair p.toPair67 d
  have := p.flat.1 x d e.1.symm
  exact ⟨e,t,u,by omega⟩

theorem singleIn (r : Parts6 G x a b U V W Q) {d} (md : d ∈ G.side x b a) :
    G.code6 x d ∈ G.singles6 x U V W Q := by
  obtain ⟨e,z,t,h⟩ := p.singleFacts md
  have ne : G.code6 x d ≠ 0 := by
    intro q;rw [← p.codeHits,q] at h;exact absurd h (by decide)
  refine List.mem_filter.mpr ⟨codeIn (p.smallCode d) ne,(Bool.and_eq_true _ _).mpr
    ⟨by simp [SixMasks.odd,p.codeHits,h],?_⟩⟩
  rw [ok,List.all_eq_true];intro y m
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp (stringsPerm.mem_iff.mp m)
  have sub : U++V++W++Q ⊆ G.missA x a :=
    List.append_subset.mpr ⟨List.append_subset.mpr ⟨List.append_subset.mpr ⟨r.u.sub,r.v.sub⟩,r.w.sub⟩,r.q.sub⟩
  apply p.fitPair (sub mc) e _ (by rw [G.commonSym];exact G.commonZero z c)
  intro eq;subst d;rw [of_decide_eq_true (List.mem_filter.mp (sub mc)).2] at t;contradiction

theorem jointIn (r : Parts6 G x a b U V W Q) {d} (md : d ∈ G.both x a b)
    (nz : G.code6 x d ≠ 0) : G.code6 x d ∈ G.joints6 x U V W Q := by
  obtain ⟨m,h⟩ := List.mem_filter.mp md
  obtain ⟨ec,t⟩ := List.mem_filter.mp m
  have e := G.memExt.mp ec
  have l : G.hits (G.block x a) d % 2 = 1 := by unfold hits;rw [← mixEval,t];rfl
  have k : G.hits (G.block x b) d % 2 = 1 := by unfold hits;rw [← mixEval,h];rfl
  have odd0 : SixMasks.odd (G.code6 x d) = false := by
    have := G.loadSumPair p.toPair67 d
    have := p.flat.1 x d e.1.symm
    simp [SixMasks.odd,p.codeHits];omega
  have ne {c} (mc : c ∈ G.missA x a) : c ≠ d := by
    intro q;subst d;rw [of_decide_eq_true (List.mem_filter.mp mc).2] at l;contradiction
  have pureOk : ok (G.list6 x Q) (G.code6 x d) := by
    rw [ok,List.all_eq_true];intro z n;obtain ⟨c,mc,rfl⟩ := listMem.mp n
    exact p.fitPair (r.q.sub mc) e (ne (r.q.sub mc)) (G.commonZero ((r.q.pureCol c mc).mpr rfl) d)
  let f := fun u => G.common (G.block x b) u d
  have opt {L u} (g : Group6 G x a b L false) (mu : u ∈ L) :
      (ok (G.list6 x L) (G.code6 x d) ∨ SixMasks.active (G.list6 x L) (G.code6 x d)) ∧
      (f u % 2 = 1 → SixMasks.active (G.list6 x L) (G.code6 x d)) := by
    have same {c} (mc : c ∈ L) : G.common (G.block x b) c d = f u := by
      unfold f;apply totalEq;intro i mi;rw [g.same c mc u mu i mi]
    have ac (o : f u % 2 = 1) : SixMasks.active (G.list6 x L) (G.code6 x d) := by
      rw [SixMasks.active,List.all_eq_true];intro z n;obtain ⟨c,mc,rfl⟩ := listMem.mp n
      have q := p.compare (g.sub mc) e (ne (g.sub mc));dsimp at q;rw [same mc] at q
      simp [SixMasks.orth,SixMasks.odd,Nat.and_comm (G.code6 x d),p.codeCommon];omega
    refine ⟨?_,ac⟩
    by_cases o : f u % 2 = 1
    · exact .inr (ac o)
    left;rw [ok,List.all_eq_true];intro z n;obtain ⟨c,mc,rfl⟩ := listMem.mp n
    by_cases off : f u = 0
    · exact p.fitPair (g.sub mc) e (ne (g.sub mc)) ((same mc).trans off)
    have q := p.compare (g.sub mc) e (ne (g.sub mc));dsimp at q;rw [same mc] at q
    apply (Bool.or_eq_true _ _).mpr;right
    simp [SixMasks.odd,Nat.and_comm (G.code6 x d),p.codeCommon];omega
  obtain ⟨u,mu⟩ := List.exists_mem_of_ne_nil U (List.length_pos_iff.mp (r.u.pos p))
  obtain ⟨v,mv⟩ := List.exists_mem_of_ne_nil V (List.length_pos_iff.mp (r.v.pos p))
  obtain ⟨w,mw⟩ := List.exists_mem_of_ne_nil W (List.length_pos_iff.mp (r.w.pos p))
  have sum : f u + f v + f w = G.hits (G.block x b) d := by
    unfold f common hits;rw [← total_add,← total_add];apply totalEq;intro i mi
    cases z : G.adj i d <;> simp [p.partition r mu mv mw i mi]
  obtain ⟨s1,t1⟩ := opt r.u mu;obtain ⟨s2,t2⟩ := opt r.v mv;obtain ⟨s3,t3⟩ := opt r.w mw
  refine List.mem_filter.mpr ⟨codeIn (p.smallCode d) nz,?_⟩
  simp only [allowedBoth,Bool.and_eq_true,Bool.or_eq_true]
  refine ⟨⟨⟨⟨⟨by simp [odd0],pureOk⟩,s1⟩,s2⟩,s3⟩,?_⟩
  by_cases a1 : f u % 2 = 1
  · exact .inl (.inl (t1 a1))
  by_cases a2 : f v % 2 = 1
  · exact .inl (.inr (t2 a2))
  exact .inr (t3 (by omega))


theorem sideCap (r : Parts6 G x a b U V W Q) {i : Nat} (h : i < 6)
    (cl : clique (row (G.singles6 x U V W Q) (2^i))) :
    total (G.side x b a) (fun d => (G.adj (G.at6 x i) d).toNat) ≤ (G.block x a).length := by
  let L := (G.side x b a).filter (G.adj (G.at6 x i))
  have sub (d) (m : d ∈ L) : G.code6 x d ∈ row (G.singles6 x U V W Q) (2^i) :=
    List.mem_filter.mpr ⟨p.singleIn r (List.mem_filter.mp m).1,
      by rw [atBit,p.codeBit h];exact (List.mem_filter.mp m).2⟩
  have n : (G.exterior x).Nodup := G.unique.sublist List.filter_sublist
  have nd : L.Nodup := ((n.sublist List.filter_sublist).sublist List.filter_sublist).sublist List.filter_sublist
  rw [← filterSum]
  apply dualBound _ _ nd (fun d y => G.adj y d) (fun d y => G.adj y d)
  intro c mc d md
  obtain ⟨m,vc⟩ := List.mem_filter.mp mc
  obtain ⟨t,vd⟩ := List.mem_filter.mp md
  obtain ⟨e,z,l,_⟩ := p.singleFacts m
  change G.common (G.block x a) c d % 2 = _
  by_cases eq : c = d
  · subst d;simpa [common,hits] using l
  have u := List.all_eq_true.mp (List.all_eq_true.mp cl _ (sub c mc)) _ (sub d md)
  simp [SixMasks.odd,p.codeCommon] at u
  have j := G.commonParity p.flat e (p.singleFacts t).1 eq (List.mem_filter.mp (p.atMem h)).1 vc vd
  rw [← p.commonEq,G.commonZero z] at j
  simp [eq];omega
#print axioms jointIn
#print axioms sideCap
end Ten
end PC90318.Graph
