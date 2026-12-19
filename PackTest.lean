import PackSix
namespace PC90318.Graph
open Walsh Local12 SixMasks
open Local12.Fast
variable {α : Type} {G : Graph α} [DecidableEq α] {x a b : α} {U V W Q : List α}
set_option linter.unusedSectionVars false

def list6 (G : Graph α) (x : α) (U : List α) := sorted6 (G.word6 x U)
theorem listPerm (L : List α) : (G.list6 x L).Perm (G.word6 x L) := List.mergeSort_perm _ _
theorem listLen (L : List α) : (G.list6 x L).length = L.length := by
  rw [(listPerm L).length_eq,word6,List.length_map]
theorem listMem {z} : z ∈ G.list6 x U ↔ ∃ c ∈ U, G.code6 x c = z :=
  (listPerm U).mem_iff.trans List.mem_map
theorem codeIn {z} (h : z < 64) (n : z ≠ 0) : z ∈ allSix :=
  (show ∀ z : Fin 64, z.val ≠ 0 → z.val ∈ allSix by decide) ⟨z,h⟩ n

namespace Ten
variable (p : G.Ten x a b)
include p

theorem fitPair {c d} (mc : c ∈ G.missA x a) (ed : G.ext x d) (ne : c ≠ d)
    (dis : G.common (G.block x b) c d = 0) :
    fit (G.code6 x d) (G.code6 x c) := by
  have t := p.compare mc ed ne;dsimp at t;rw [dis,Nat.zero_add] at t
  unfold fit SixMasks.odd;rw [Nat.and_comm,p.codeCommon]
  rcases t with z|o
  · have l : G.code6 x c &&& G.code6 x d < 64 := Nat.lt_of_le_of_lt Nat.and_le_left (p.smallCode c)
    have h := (sixZ ⟨_,l⟩).mp ((p.codeCommon c d).trans z)
    simp [show G.code6 x c &&& G.code6 x d = 0 from h]
  simp [o]

theorem within {s} (g : Group6 G x a b U s) {c d} (mc : c ∈ U) (md : d ∈ U) (ne : c ≠ d) :
    G.code6 x c ≠ G.code6 x d ∧
    (if s then fit else SixMasks.orth) (G.code6 x c) (G.code6 x d) := by
  have k : G.common (G.block x b) c d = G.hits (G.block x b) c := by
    apply totalEq;intro i mi;simp [g.same d md c mc i mi]
  have z := p.compare (g.sub mc) (g.ext md) ne
  dsimp at z;rw [k] at z
  have pos := (g.ext mc).2.2
  have t := G.loadSumPair p.toPair67 c
  rw [of_decide_eq_true (List.mem_filter.mp (g.sub mc)).2] at t
  constructor
  · intro eq
    have e := p.codeCommon c d
    rw [← eq,Nat.and_self,p.codeHits] at e
    have := p.flat.1 _ _ (g.ext mc).1.symm;omega
  cases s with
  | true =>
    apply p.fitPair (g.sub md) (g.ext mc) (Ne.symm ne)
    exact G.commonZero ((g.pureCol d md).mpr rfl) c
  | false =>
    have u := G.oddHit p.flat p.hb (g.ext mc) (Nat.pos_of_ne_zero (fun e => Bool.noConfusion ((g.pureCol c mc).mp e)))
    simp [SixMasks.orth,SixMasks.odd,p.codeCommon];omega

theorem part {s} (g : Group6 G x a b U s) {A} (okA : ∀ c ∈ U, ok A (G.code6 x c)) :
    Part A s (G.list6 x U) := by
  refine ⟨?_,?_,p.rowXor g (listPerm U)⟩
  · intro z mz;obtain ⟨c,m,rfl⟩ := listMem.mp mz
    have t := p.colParity g m
    refine ⟨codeIn (p.smallCode c) ?_,?_,okA c m⟩
    · intro e;have k := p.codeHits c;rw [e,show Fast.six 0 = 0 by decide] at k
      have l := G.loadSumPair p.toPair67 c
      rw [of_decide_eq_true (List.mem_filter.mp (g.sub m)).2] at l
      have := (g.ext m).2.2
      cases s with
      | true => rw [(g.pureCol c m).mpr rfl] at l;omega
      | false => simp at t;omega
    cases s <;> simp [SixMasks.odd,p.codeHits,t]
  have nd : (G.word6 x U).Nodup := by
    rw [word6,List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun m n e => (p.within g m n e).1) g.nd
  have sort : (G.list6 x U).Pairwise (fun i j => decide (i ≤ j) = true) :=
    List.sorted_mergeSort (le := fun i j => decide (i ≤ j)) (by simp;intros;omega)
      (by simp;intros;omega) _
  apply List.Pairwise.imp_of_mem _ (sort.and ((listPerm U).symm.nodup nd))
  intro i j mi mj e
  obtain ⟨c,m,rfl⟩ := listMem.mp mi
  obtain ⟨d,n,rfl⟩ := listMem.mp mj
  exact ⟨Nat.lt_of_le_of_ne (of_decide_eq_true e.1) e.2,
    (p.within g m n (fun h => e.2 (congrArg (G.code6 x) h))).2⟩

theorem compat {s} (g : Group6 G x a b U false) (f : Group6 G x a b V s)
    (sep : ∀ c ∈ U, ∀ d ∈ V, ∀ i ∈ G.block x b, ¬ (G.adj i c ∧ G.adj i d)) :
    ∀ d ∈ V, ok (G.list6 x U) (G.code6 x d) := by
  intro d md;rw [ok,List.all_eq_true];intro z mz
  obtain ⟨c,m,rfl⟩ := listMem.mp mz
  have z : G.common (G.block x b) c d = 0 := by
    unfold common;rw [totalEq (g := fun _ => 0) (by
      intro i mi;have h := sep c m d md i mi
      cases u : G.adj i c <;> cases v : G.adj i d <;> simp [u,v] at h ⊢),constantSum,Nat.mul_zero]
  apply p.fitPair (g.sub m) (f.ext md) _ z
  intro e;subst d
  simp [common] at z
  exact Bool.noConfusion ((g.pureCol c m).mp z)

theorem tested (r : Parts6 G x a b U V W Q) :
    SixMasks.test (G.list6 x U) (G.list6 x V) (G.list6 x W) (G.list6 x Q) := by
  obtain ⟨u,mu⟩ := List.exists_mem_of_ne_nil U (List.length_pos_iff.mp (r.u.pos p))
  obtain ⟨v,mv⟩ := List.exists_mem_of_ne_nil V (List.length_pos_iff.mp (r.v.pos p))
  obtain ⟨w,mw⟩ := List.exists_mem_of_ne_nil W (List.length_pos_iff.mp (r.w.pos p))
  have pureOk {L} (g : Group6 G x a b L false) :=
    p.compat g r.q (by
      intro c m d n i mi e
      exact Nat.ne_of_gt (G.hitsPos.mpr ⟨i,mi,e.2⟩) ((r.q.pureCol d n).mpr rfl))
  have okUV := p.compat r.u r.v (by
    intro c m d n i mi e;have := p.partition r m n mw i mi;simp [e] at this;omega)
  have okUW := p.compat r.u r.w (by
    intro c m d n i mi e;have := p.partition r m mv n i mi;simp [e] at this)
  have okVW := p.compat r.v r.w (by
    intro c m d n i mi e;have := p.partition r mu m n i mi;simp [e] at this)
  have all {D L} (h : ∀ c ∈ L, ok D (G.code6 x c)) : (G.list6 x L).all (ok D) := by
    rw [List.all_eq_true];intro z m;obtain ⟨c,n,rfl⟩ := listMem.mp m;exact h c n
  apply verified (p.part r.u (A := []) (by simp [ok])) (p.part r.v okUV) (p.part r.w okUW)
    (p.part r.q (pureOk r.u)) (by rw [listLen,r.two]) (by rw [listLen];exact r.lb)
    (by rw [listLen];exact r.lc) (by rw [listLen,listLen];exact r.cap)
    (by rw [listLen,listLen,listLen];exact r.len)
    (all okVW) (all (pureOk r.v)) (all (pureOk r.w))
  apply p.colGram r
  simpa only [word6,List.map_append] using (((listPerm (G := G) (x := x) U).append
    (listPerm V)).append (listPerm W)).append (listPerm Q)
#print axioms tested
end Ten
end PC90318.Graph

