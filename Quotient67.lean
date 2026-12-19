import Rank67
namespace PC90318.Graph
open Walsh Pivots
variable {α : Type} {G : Graph α} [DecidableEq α] {x a : α}
def directions (G : Graph α) (x a : α) := (G.nbrs x).filter (· != a)
def ker2 (G : Graph α) (x a : α) : Space α where
  mem u := Span (G.V.map G.adj) u ∧ Off (G.nbrs x) u ∧
    ∀ i ∈ G.directions x a, G.probe x a i u = 0
  zero := ⟨.zero,fun _ _ => rfl,by intro i _;simp [probe,ip,zeroV,constantSum]⟩
  add := by
    intro u v m n
    exact ⟨.add m.1 n.1,fun i t => by simp [plus,m.2.1 i t,n.2.1 i t],
      fun i t => by rw [G.probeAdd,m.2.2 i t,n.2.2 i t]⟩

namespace Iso16
theorem independent (p : G.Iso16 x) {i j} (mi : i ∈ G.nbrs x) (mj : j ∈ G.nbrs x) :
    G.adj i j = false := by
  apply Bool.eq_false_iff.mpr;intro e
  have xi := G.memNbr.mp mi
  have n : i ≠ x := by intro q;subst i;simp [G.loopless] at xi
  have := (G.memFamily.mp (G.inFamily n (G.memNbr.mp mj) e)).2
  rw [p.iso i mi] at this;omega

theorem unitProbe (p : G.Iso16 x) (ha : G.adj x a) {i j}
    (mi : i ∈ G.directions x a) (mj : j ∈ G.directions x a) :
    G.probe x a i (G.adj j) = (decide (i = j)).toNat := by
  obtain ⟨u,n⟩ := List.mem_filter.mp mi
  obtain ⟨v,m⟩ := List.mem_filter.mp mj
  simp at n m
  rw [← G.transposeLift,G.onNeighbour p.flat ha (G.memNbr.mp u) (G.memNbr.mp v) n m]
  simp [eq_comm]

theorem tiny (p : G.Iso16 x) (ha : G.adj x a) :
    ∃ J, J.length ≤ 2 ∧ Controls (G.ker2 x a) G.V J := by
  classical
  let Q := G.ker2 x a
  obtain ⟨J,b⟩ := basis Q G.V
  refine ⟨J,?_,b.ctrl⟩
  let f := fun i => if m : i ∈ J then (b.free.2 i m).choose else zeroV
  have info (i) (m : i ∈ J) : Q (f i) ∧ f i i = true ∧ ∀ j ∈ J, i ≠ j → f i j = false := by
    simpa [f,m] using (b.free.2 i m).choose_spec
  let seed : Many (G.V.map G.adj) Q.mem 0 :=
    ⟨[zeroV],by simp,by intro w h;simp at h;subst w;exact .zero,
      by intro w h;simp at h;subst w;exact Q.zero,rfl⟩
  have first : Nonempty (Many (G.V.map G.adj) Q.mem (0 + J.length)) := by
    apply grow J b.free.1 Q.mem (fun _ _ => Q.add) f
      (fun i m => ⟨(info i m).1.1,(info i m).1⟩) (fun i u => (u i).toNat) _ _ _ seed
    · intro i _ w m;change w ∈ [zeroV] at m;simp at m;subst w;rfl
    · intro i _ u v;dsimp [plus];cases u i <;> cases v i <;> rfl
    · intro i m;simp [(info i m).2.1]
    · intro i m j n e;simp [(info j n).2.2 i m (Ne.symm e)]
  obtain ⟨q⟩ := first
  let A := G.directions x a
  have nd : A.Nodup := (G.nbrUnique x).sublist List.filter_sublist
  let P := Off (G.nbrs x)
  let r : Many (G.V.map G.adj) P (0 + J.length) :=
    ⟨q.words,q.nd,q.span,fun w m => (q.property w m).2.1,q.size⟩
  have next : Nonempty (Many (G.V.map G.adj) P (0 + J.length + A.length)) := by
    apply grow A nd P _ G.adj _ (G.probe x a) (fun i _ => G.probeAdd x a i) _ _ r
    · intro i m w t;exact (q.property w t).2.2 i m
    · intro u v h k i m;simp [plus,h i m,k i m]
    · intro i m;exact ⟨.row (List.mem_map.mpr ⟨i,G.complete i,rfl⟩),
        fun _ t => p.independent (List.mem_filter.mp m).1 t⟩
    · intro i m;simp [p.unitProbe ha m m]
    · intro i m j n e;simp [p.unitProbe ha m n,e]
  obtain ⟨B⟩ := next
  let base : Many (G.V.map G.adj) (fun _ => True) (0 + J.length + A.length) :=
    ⟨B.words,B.nd,B.span,fun _ _ => trivial,B.size⟩
  have facts : ∀ i ∈ A, G.adj x i ∧ i ≠ a := by
    intro i m;obtain ⟨mi,ne⟩ := List.mem_filter.mp m
    exact ⟨G.memNbr.mp mi,by simpa using ne⟩
  have growA : Nonempty (Many (G.V.map G.adj) (fun _ => True) (0 + J.length + A.length + A.length)) := by
    apply grow A nd (fun _ => True) (by intros;trivial) (G.liftPair x a)
      (fun i _ => ⟨G.liftIn x a i,trivial⟩) (fun i w => (w i).toNat) _ _ _ base
    · intro i mi w mw;simp [B.property w mw i (G.memNbr.mpr (facts i mi).1)]
    · intro i _ u v;dsimp [plus];cases u i <;> cases v i <;> rfl
    · intro i mi
      obtain ⟨hi,ne⟩ := facts i mi
      simpa using G.onNeighbour p.flat ha hi hi ne ne
    · intro i mi j mj ne
      simpa [ne] using G.onNeighbour p.flat ha (facts j mj).1 (facts i mi).1
        (facts j mj).2 (facts i mi).2
  obtain ⟨t⟩ := growA
  have h : 0 + J.length + A.length + A.length ≤ G.binaryRank := manyBound t
  have e : G.deg x = 1 + A.length := removeLength _ a (G.nbrUnique x) (G.memNbr.mpr ha)
  have := G.adjacencyRank67 p.flat p.conn p.odd p.small
  have := p.deg;omega

end Iso16
def correction (G : Graph α) (x a w : α) := (G.directions x a).filter (fun i => decide (G.probe x a i (G.adj w) = 1))
def clean (G : Graph α) (x a w : α) := plus (G.adj w) (mix G.adj (G.correction x a w))
namespace Iso16
variable {w : α}
theorem inKer (p : G.Iso16 x) (ha : G.adj x a) (off : Off (G.nbrs x) (G.adj w)) :
    G.ker2 x a (G.clean x a w) := by
  let L := G.correction x a w
  have sub : L ⊆ G.directions x a := List.filter_sublist.subset
  have n : L.Nodup := ((G.nbrUnique x).sublist List.filter_sublist).sublist List.filter_sublist
  refine ⟨.add (.row (List.mem_map.mpr ⟨w,G.complete w,rfl⟩))
    (mixIn _ _ _ (by intro i _;exact .row (List.mem_map.mpr ⟨i,G.complete i,rfl⟩))),?_,?_⟩
  · intro i mi
    have e := mixEval G.adj L i
    rw [totalEq (g := fun _ => 0) (by intro j mj;simp [p.independent (List.mem_filter.mp (sub mj)).1 mi]),constantSum] at e
    have z : mix G.adj L i = false := by simpa using e
    simp [clean,plus,off i mi,show mix G.adj (G.correction x a w) i = false from z]
  intro i mi
  rw [clean,G.probeAdd,G.probeMix,totalEq (g := fun j => (decide (j = i)).toNat)
    (by intro j mj;simpa [eq_comm] using p.unitProbe ha mi (sub mj)),countOne _ n]
  have u : G.probe x a i (G.adj w) < 2 := Nat.mod_lt _ (by decide)
  by_cases e : G.probe x a i (G.adj w) = 1
  · simp [L,correction,mi,e]
  simp [L,correction,mi,e];omega

theorem edgeValue (p : G.Iso16 x) {i j : α} (mi : i ∈ G.nbrs x) (mj : j ∈ G.nbrs x)
    (ne : i ≠ j) (L : List α) (sub : L ⊆ G.nbrs x) :
    G.probe x i j (mix G.adj L) = (multiplicity L i + multiplicity L j) % 2 := by
  rw [G.probeMix,multiplicity,multiplicity,← total_add]
  apply modEq;intro b mb
  have e := G.memNbr.mp (sub mb)
  unfold probe;rw [G.pattern p.flat (G.memNbr.mp mi) (G.memNbr.mp mj) e (Ne.symm ne),G.sym b x,e]
  by_cases u : b = i
  · subst b;simp [ne]
  by_cases v : b = j <;> simp [u,v,Ne.symm ne]

theorem triangle (p : G.Iso16 x) {u v i j k : α} (eq : G.clean x a u = G.clean x a v)
    (mi : i ∈ G.nbrs x) (mj : j ∈ G.nbrs x) (mk : k ∈ G.nbrs x)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    (G.probe x i j (G.adj u) + G.probe x j k (G.adj u) + G.probe x k i (G.adj u)) % 2 =
    (G.probe x i j (G.adj v) + G.probe x j k (G.adj v) + G.probe x k i (G.adj v)) % 2 := by
  have sub (w) : G.correction x a w ⊆ G.nbrs x :=
    fun _ m => (List.mem_filter.mp (List.mem_filter.mp m).1).1
  have pair (b c) (mb : b ∈ G.nbrs x) (mc : c ∈ G.nbrs x) (ne : b ≠ c) := by
    have t := congrArg (G.probe x b c) eq
    rw [clean,clean,G.probeAdd,G.probeAdd,p.edgeValue mb mc ne _ (sub u),p.edgeValue mb mc ne _ (sub v)] at t
    exact t
  have := pair i j mi mj ij
  have := pair j k mj mk jk
  have := pair k i mk mi ki
  omega
#print axioms tiny
end Iso16
end PC90318.Graph

