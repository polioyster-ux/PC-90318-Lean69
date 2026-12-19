import CellCount
namespace PC90318.Graph
open Walsh
variable {α : Type} {G : Graph α} [DecidableEq α] {x w : α} {R B S C : List α}
namespace Cell
set_option linter.unusedSectionVars false
theorem off (h : G.Cell x w R B) {i b : α} (mi : i ∈ G.nbrs x) (ni : i ∉ R) (mb : b ∈ B) :
    G.adj i b = false :=
  Bool.eq_false_iff.mpr (fun f => ni ((h.closed i mi b (h.cols mb) f).mpr mb))

theorem apart (h : G.Cell x w R B) (k : G.Cell x w S C) {b : α} (mb : b ∈ C) (nb : b ∉ B) :
    ∀ i ∈ S, i ∉ R := by
  intro i mi mr
  obtain ⟨j,xj,bj,_⟩ := k.dual b mb b mb
  have n := G.memNbr.mpr xj
  have mj := (k.closed j n b (k.cols mb) (G.rev bj)).mpr mb
  obtain ⟨u,wu,iu,ju⟩ := k.joint i mi j mj
  have m := G.memNbr.mpr wu
  have v := (h.closed i (h.rows mr) u m iu).mp mr
  exact nb ((h.closed j n b (k.cols mb) (G.rev bj)).mp ((h.closed j n u m ju).mpr v))

theorem memberMiss (h : G.Cell x w R B) (k : G.Cell x w S C) (p : G.Iso16 x)
    (dis : ∀ i ∈ S, i ∉ R) : C ⊆ G.missed x R := by
  intro c mc
  unfold missed;rw [p.ext];refine List.mem_filter.mpr ⟨k.mem mc,decide_eq_true ?_⟩
  apply Nat.eq_zero_of_not_pos;intro t
  obtain ⟨i,m,e⟩ := G.hitsPos.mp t
  exact dis i ((k.closed i (h.rows m) c (k.cols mc) e).mpr mc) m

theorem sectionSize (h : G.Cell x w R B) (k : G.Cell x w S C) (p : G.Iso16 x)
    (dis : ∀ i ∈ S, i ∉ R) {i : α} (mi : i ∈ G.nbrs x) (ni : i ∉ R) (si : i ∉ S)
    (v : Bool) :
    let N := (G.missed x R).filter (fun b => decide (b ∉ C))
    3 ≤ (N.filter fun b => G.adj i b == v).length := by
  intro N
  let D := N.filter (fun b => G.adj i b == v)
  have nn : (G.missed x R).Nodup := by unfold missed;rw [p.ext];exact (G.familyND x).sublist List.filter_sublist
  have both (y) (my : y ∈ S) : total D (fun c => (G.adj y c).toNat) % 2 = 1 := by
    have m := k.rows my
    have s := dis y my
    have e := h.missGram p mi ni m s
    have t := h.missGram p m s m s
    have ne : i ≠ y := by intro q;subst i;contradiction
    simp [ip,ne] at e t
    rw [Pivots.diffSum nn k.cn (h.memberMiss k p dis)] at e t
    rw [totalEq (L := C) (g := fun _ => 0) (by intro c mc;simp [k.off mi si mc]),constantSum,Nat.mul_zero,Nat.zero_add] at e
    have ev := k.flip.even p.flat my
    rw [G.hitRow] at ev
    unfold D N;rw [crossFilter _ _ (G.adj y)]
    cases v with
    | true => simpa using e
    | false =>
      have u : total N (fun c => ((G.adj i c == false) && G.adj y c).toNat) +
          total N (fun c => (G.adj i c && G.adj y c).toNat) = total N (fun c => (G.adj y c).toNat) := by
        rw [← total_add];apply totalEq;intro c _;cases G.adj i c <;> simp
      unfold N at u;omega
  have facts (c) (mc : c ∈ D) : c ∈ G.family x ∧ c ∉ C := by
    obtain ⟨m,n⟩ := List.mem_filter.mp (List.mem_filter.mp mc).1
    unfold missed at m;rw [p.ext] at m
    exact ⟨(List.mem_filter.mp m).1,of_decide_eq_true n⟩
  let T := D.filter (mix G.adj S)
  have row (y) (my : y ∈ S) : total T (fun c => (G.adj y c).toNat) % 2 = 1 := by
    rw [← both y my];unfold T;rw [sumFiltered];congr 1;apply totalEq;intro c mc
    cases e : G.adj y c with
    | false => simp
    | true =>
      have t := k.oddHit p.flat (facts c mc).1 (facts c mc).2 (G.hitsPos.mpr ⟨y,my,e⟩)
      unfold Graph.hits at t;rw [← mixEval] at t
      simp [show mix G.adj S c = true by simpa using t]
  have q := modEq (L := S) (f := fun y => total T (fun c => (G.adj y c).toNat)) (g := fun _ => 1) row
  rw [swapTotal S T (fun y c => (G.adj y c).toNat),constantSum,Nat.mul_one,k.odd p.flat] at q
  have t := modEq (L := T) (f := G.hits S) (g := fun _ => 1) (by
    intro c mc;unfold Graph.hits;rw [← mixEval,(List.mem_filter.mp mc).2];rfl)
  rw [constantSum,Nat.mul_one] at t
  have notOne : T.length ≠ 1 := by
    intro e;obtain ⟨c,eq⟩ := List.length_eq_one_iff.mp e
    have mc : c ∈ T := by rw [eq];simp
    apply Nat.ne_of_lt (k.proper p.flat (facts c (List.mem_filter.mp mc).1).1)
    rw [← Nat.mul_one S.length,← constantSum];unfold Graph.hits;apply totalEq
    intro y my;have u := row y my;cases a : G.adj y c <;> simp [eq,total,a] at u ⊢
  have l : T.length ≤ D.length := List.length_filter_le _ _
  change 3 ≤ D.length
  unfold Graph.hits at t;omega


theorem unionSize (h : G.Cell x w R B) (k : G.Cell x w S C) (p : G.Iso16 x)
    (dis : ∀ i ∈ S, i ∉ R) : R.length + S.length = 16 := by
  have n : (S ++ R).Nodup := by
    rw [List.Nodup,List.pairwise_append]
    exact ⟨k.rn,h.rn,fun i m j t e => dis i m (e.symm ▸ t)⟩
  have sub : S ++ R ⊆ G.nbrs x := fun _ m => (List.mem_append.mp m).elim (fun a => k.rows a) (fun a => h.rows a)
  let O := (G.nbrs x).filter (fun i => decide (i ∉ S ++ R))
  have eq : 16 = S.length + R.length + O.length := by
    have d := p.deg;unfold deg at d
    simpa [constantSum,d,O] using Pivots.diffSum (G.nbrUnique x) n sub (fun _ => 1)
  have := h.minSize p
  have := k.minSize p
  have := h.odd p.flat
  have := k.odd p.flat
  apply Classical.byContradiction;intro bad
  have len : R.length = 7 := by omega
  obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil O (List.length_pos_iff.mp (by omega))
  obtain ⟨mi,ni⟩ := List.mem_filter.mp m
  simp at ni
  have u := h.sectionSize k p dis mi ni.2 ni.1 true
  have v := h.sectionSize k p dis mi ni.2 ni.1 false
  let N := (G.missed x R).filter (fun b => decide (b ∉ C))
  have eqn : (G.missed x R).length = C.length + N.length := by
    have nn : (G.missed x R).Nodup := by unfold missed;rw [p.ext];exact (G.familyND x).sublist List.filter_sublist
    simpa [constantSum,N] using Pivots.diffSum nn k.cn (h.memberMiss k p dis) (fun _ => 1)
  have e : (N.filter fun b => G.adj i b == true).length + (N.filter fun b => G.adj i b == false).length = N.length := by
    rw [filterSum,filterSum,← total_add,totalEq (g := fun _ => 1) (by intro b _;cases G.adj i b <;> rfl),constantSum,Nat.mul_one]
  have z := colorBound p.flat p.conn p.odd h len
  rw [← p.ext,p.deg] at z
  have := h.count p
  have := p.cap
  have := k.square p.flat
  unfold selected at *
  dsimp only at u v
  unfold N at *
  omega
#print axioms unionSize
end Cell
end PC90318.Graph
