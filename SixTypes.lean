import Independent67
namespace PC90318.Graph
open Walsh Pivots
variable {α : Type} {G : Graph α} [DecidableEq α] {x a b : α}
structure Ten (G : Graph α) (x a b : α)  : Prop extends G.Pair67 x a b where
  flat : G.Flat
  conn : G.Connected
  odd : G.V.length % 2 = 1
  six : (G.inactive x).length = 6
  low : (G.block x a).length ≤ 5

abbrev missA (G : Graph α) (x a : α) := G.missed x (G.block x a)
namespace Ten
variable (p : G.Ten x a b)
include p
theorem nd : (G.missA x a).Nodup := (G.unique.sublist List.filter_sublist).sublist List.filter_sublist
theorem range : (G.missA x a).length ∈ [10,11] := by
  have t := G.missingCount p.flat p.conn p.odd p.ha p.hb p.actB p.ne p.cover
  have := G.inactiveSizePair p.toPair67
  have := p.six
  have := (G.smallMiss67 p.flat p.conn p.odd p.small p.degree p.ha p.actA p.low).2
  simp [p.degree] at t
  simp [missA];omega
theorem absent {i} (m : i ∈ G.inactive x) : i ∉ G.block x a ∧ i ∉ G.block x b := by
  have t := G.partitionBitPair p.toPair67 (List.mem_filter.mp m).1
  simp [m] at t;exact t
theorem gram {i j} (m : i ∈ G.inactive x) (n : j ∈ G.inactive x) :
    ip (G.missA x a) (G.adj i) (G.adj j) = (decide (j ≠ i)).toNat := by
  rw [missA,G.missedGram p.flat p.conn p.odd p.ha (G.memNbr.mp (List.mem_filter.mp m).1)
    (G.memNbr.mp (List.mem_filter.mp n).1) (p.absent m).1 (p.absent n).1,G.inactiveBlock p.flat m]
  simp
theorem cross {i y} (m : i ∈ G.inactive x) (n : y ∈ G.block x b) :
    ip (G.missA x a) (G.adj i) (G.adj y) = 1 := by
  have ny : y ∉ G.block x a := fun h => p.ne ((G.sameBlock p.flat p.ha h).symm.trans (G.sameBlock p.flat p.hb n))
  rw [missA,G.missedGram p.flat p.conn p.odd p.ha (G.memNbr.mp (List.mem_filter.mp m).1)
    (G.memNbr.mp (List.mem_filter.mp n).1) (p.absent m).1 ny,G.inactiveBlock p.flat m]
  have ne : y ≠ i := by intro e;subst y;exact (p.absent m).2 n
  simp [ne]
theorem zero {y z} (m : y ∈ G.block x b) (n : z ∈ G.block x b) :
    ip (G.missA x a) (G.adj y) (G.adj z) = 0 := by
  have e := G.sameBlock p.flat p.hb m
  have f := G.sameBlock p.flat p.hb n
  rw [missA,G.outsideGram p.flat p.conn p.odd p.ha (G.memNbr.mp (List.mem_filter.mp m).1)
    (G.memNbr.mp (List.mem_filter.mp n).1) (by rw [e];exact p.ne.symm) (by rw [f];exact p.ne.symm),e,f];simp

def Diff (G : Graph α) (x b : α) (u : Vec α) :=
  ∃ y ∈ G.block x b, ∃ z ∈ G.block x b, u = plus (G.adj y) (G.adj z)
theorem ort {u v} (h : Diff G x b u) (k : Diff G x b v) :
    ip (G.missA x a) u v = 0 := by
  obtain ⟨y,m,z,n,rfl⟩ := h
  obtain ⟨i,r,j,s,rfl⟩ := k
  unfold plus;rw [ipAdd,symIP,ipAdd,p.zero r m,p.zero s m,symIP _ (G.adj z),ipAdd,p.zero r n,p.zero s n]

theorem limit {T : List (Vec α × Vec α)} (flag : Flag (G.missA x a) T)
    (inT : ∀ t ∈ T, Diff G x b t.1) : T.length ≤ 2 := by
  let M := G.missA x a
  let V := fun i => plus (G.adj i) (G.adj b)
  let F := (G.inactive x).map (fun i => (G.adj i,V i))
  have mb := G.selfLink p.flat x b p.hb
  have f : Flag M F := by
    apply flagDual ((G.nbrUnique x).sublist List.filter_sublist) G.adj V
    intro i mi j mj;unfold V plus M
    rw [symIP,ipAdd,p.gram mj mi,symIP _ (G.adj b),p.cross mi mb]
    by_cases q : i = j <;> simp [q]
  have ann (t) (mt : t ∈ T) (i) (mi : i ∈ G.inactive x) : ip M t.1 (G.adj i) = 0 ∧ ip M t.1 (V i) = 0 := by
    obtain ⟨y,r,z,s,e⟩ := inT t mt
    have u : ip M t.1 (G.adj i) = 0 := by
      rw [e];unfold plus M;rw [ipAdd,symIP,p.cross mi r,symIP _ (G.adj z),p.cross mi s]
    refine ⟨u,?_⟩
    unfold V plus;rw [symIP,ipAdd,symIP,u,symIP _ (G.adj b),e];unfold plus M
    rw [ipAdd,p.zero r mb,p.zero s mb]
  have j := triJoin flag f (by
    intro t mt z mz;obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mz;exact (ann t mt i mi).2)
  have l := triBound p.nd (triJoin j (flipFlag flag) (by
    intro u mu v mv;obtain ⟨t,mt,rfl⟩ := List.mem_map.mp mv
    have n := List.mem_reverse.mp mt
    rcases List.mem_append.mp mu with m|m
    · exact p.ort (inT u m) (inT t n)
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
    exact (symIP _ _ _).trans (ann t n i mi).1))
  have r := p.range
  simp [F,p.six] at l;simp at r;omega

theorem constant {c t} (mc : c ∈ G.missA x a) (mt : t ∈ G.missA x a)
    (same : ∀ u, Diff G x b u → u c = u t) :
    ∀ y ∈ G.block x b, G.adj y c = G.adj y t := by
  intro y m
  apply Classical.byContradiction;intro ne
  have inv (z) (n : z ∈ G.block x b) : G.adj z c ≠ G.adj z t := by
    have e := same _ ⟨y,m,z,n,rfl⟩
    intro q;unfold plus at e;rw [q] at e
    cases G.adj z t <;> simp_all
  have l : G.hits (G.block x b) c + G.hits (G.block x b) t = (G.block x b).length := by
    unfold hits;rw [← total_add,totalEq (g := fun _ => 1) (by
      intro z n;have := inv z n
      cases h : G.adj z c <;> cases k : G.adj z t <;> simp [h,k] at this ⊢),constantSum,Nat.mul_one]
  have pos (v) (mv : v ∈ G.missA x a) := G.partialHit p.flat p.hb p.actB (G.memExt.mp (List.mem_filter.mp mv).1)
  have := pos c mc
  have := pos t mt
  have := G.oddHit p.flat p.hb (G.memExt.mp (List.mem_filter.mp mc).1) (by omega)
  have := G.oddHit p.flat p.hb (G.memExt.mp (List.mem_filter.mp mt).1) (by omega)
  have := G.blockOdd p.flat x b p.hb;omega

theorem types : ∃ d e, Diff G x b d ∧ Diff G x b e ∧
    ∀ c ∈ G.missA x a, ∀ t ∈ G.missA x a, d c = d t → e c = e t →
      ∀ y ∈ G.block x b, G.adj y c = G.adj y t := by
  let M := G.missA x a
  obtain ⟨r,mr⟩ := List.exists_mem_of_ne_nil (G.inactive x) (List.length_pos_iff.mp (by rw [p.six];decide))
  have all (y) (my : y ∈ G.block x b) : ∃ i ∈ M, G.adj y i := by
    have h := p.cross mr my;unfold ip at h
    obtain ⟨i,mi,t⟩ := (positiveBit M (fun i => G.adj r i && G.adj y i)).mp (by unfold M;omega)
    exact ⟨i,mi,(Bool.and_eq_true _ _ |>.mp t).2⟩
  obtain ⟨i,mi,j,mj,y,my,z,mz,v,mv,w,mw,u,r,s⟩ :=
    G.twoPatterns p.flat p.hb p.actB (M := M) List.filter_sublist.subset all
  let d := plus (G.adj y) (G.adj z)
  let e := plus (G.adj v) (G.adj w)
  have hd : Diff G x b d := ⟨y,my,z,mz,rfl⟩
  have he : Diff G x b e := ⟨v,mv,w,mw,rfl⟩
  have di : d i := by simp [d,plus,u]
  have ei : e i = false := by simp [e,plus,r]
  have ej : e j := by simp [e,plus,s]
  refine ⟨d,e,hd,he,?_⟩
  intro c mc t mt dc ec
  apply p.constant mc mt;intro f hf
  apply Classical.byContradiction;intro ne
  let g := plus (delta c) (delta t)
  have dot (a : Vec α) : ip M a g = ((a c).toNat + (a t).toNat) % 2 := by
    unfold g plus M;rw [symIP,ipAdd,atDelta p.nd mc,atDelta p.nd mt]
  have flag : Flag M [(e,delta j),(d,delta i),(f,g)] := by
    have a : ip M f g = 1 := by rw [dot];cases h : f c <;> cases k : f t <;> simp [h,k] at ne ⊢
    have l : ip M e g = 0 := by rw [dot,ec];cases e t <;> rfl
    have o : ip M d g = 0 := by rw [dot,dc];cases d t <;> rfl
    have nd : M.Nodup := p.nd
    simp [Flag,Tri,a,l,o,symIP M e (delta j),symIP M e (delta i),symIP M d (delta i),
      atDelta nd mi,atDelta nd mj,di,ei,ej]
  have bad := p.limit flag (by
    intro z m;simp at m;rcases m with rfl|rfl|rfl
    · exact he
    · exact hd
    exact hf)
  simp at bad
end Ten
end PC90318.Graph
