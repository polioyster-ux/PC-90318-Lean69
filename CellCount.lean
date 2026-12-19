import CellSize
namespace PC90318.Graph
open Walsh
variable {α : Type} {G : Graph α} [DecidableEq α] {x w : α} {R B : List α}
structure Iso16 (G : Graph α) (x : α) : Prop where
  flat : G.Flat
  conn : G.Connected
  odd : G.V.length % 2 = 1
  small : G.V.length ≤ 67
  deg : G.deg x = 16
  iso : ∀ i ∈ G.nbrs x, G.codeg x i = 0

theorem Iso16.ext (p : G.Iso16 x) : G.exterior x = G.family x := by
  unfold exterior family
  apply List.filter_congr
  intro b _
  by_cases e : G.adj x b
  · simp [e,p.iso b (G.memNbr.mpr e)]
  simp [e]
theorem Iso16.cap (p : G.Iso16 x) : (G.family x).length ≤ 50 := by
  have t := G.distanceBound x;rw [p.ext,p.deg] at t;have := p.small;omega

namespace Cell
theorem split (h : G.Cell x w R B) (p : G.Iso16 x) (f : α → Nat) :
    total (G.family x) f = total B f + total (G.selected x R) f + total (G.missed x R) f := by
  unfold selected missed
  rw [p.ext,sumFiltered,sumFiltered,
    Pivots.diffSum (G.familyND x) h.cn (show B ⊆ G.family x from fun _ m => h.mem m) f,
    sumFiltered,Nat.add_assoc,← total_add]
  congr 1;apply totalEq;intro b mb
  have e := mixEval G.adj R b
  change _ = G.hits R b % 2 at e
  by_cases m : b ∈ B
  · have t := h.even p.flat m
    have l := (G.memFamily.mp mb).2;rw [← h.hits m] at l
    rw [t] at e
    have z : mix G.adj R b = false := by simpa using e
    simp [m,z,Nat.ne_of_gt l]
  by_cases z : G.hits R b = 0
  · rw [z] at e
    have off : mix G.adj R b = false := by simpa using e
    simp [m,z,off]
  rw [h.oddHit p.flat mb m (Nat.pos_of_ne_zero z)] at e
  have on : mix G.adj R b = true := by simpa using e
  simp [m,z,on]

theorem count (h : G.Cell x w R B) (p : G.Iso16 x) :
    (G.family x).length = R.length + (G.selected x R).length + (G.missed x R).length := by
  simpa [constantSum,h.square p.flat] using h.split p (fun _ => 1)

theorem cut (h : G.Cell x w R B) (p : G.Iso16 x) : G.OddCut x R := by
  refine ⟨h.rows,h.odd p.flat,?_⟩
  intro i mi
  have e := G.hitsNbr x i
  unfold Graph.hits at *
  rw [p.iso i mi,Pivots.diffSum (G.nbrUnique x) h.rn h.rows] at e
  omega

theorem missGram (h : G.Cell x w R B) (p : G.Iso16 x) {i j : α}
    (mi : i ∈ G.nbrs x) (ni : i ∉ R) (mj : j ∈ G.nbrs x) (nj : j ∉ R) :
    ip (G.missed x R) (G.adj i) (G.adj j) = (decide (i ≠ j)).toNat := by
  have t := G.familyGram p.flat p.conn p.odd (G.memNbr.mp mi) j
  have s := G.cutGram p.flat p.conn p.odd (h.cut p) (G.memNbr.mp mi) (G.memNbr.mp mj)
  unfold multiplicity at s
  rw [countOne R h.rn i,countOne R h.rn j] at s
  unfold ip at *
  rw [h.split p,G.memNbr.mp mj] at t
  rw [totalEq (L := B) (g := fun _ => 0) (by
    intro b mb
    have off := Bool.eq_false_iff.mpr (fun f => ni ((h.closed i mi b (h.cols mb) f).mpr mb))
    simp [off]),constantSum,Nat.mul_zero] at t
  by_cases e : i = j <;> simp [ni,nj,e] at s t ⊢ <;> omega

theorem missLower (h : G.Cell x w R B) (p : G.Iso16 x) (small : R.length ≤ 13) :
    16 ≤ R.length + (G.missed x R).length := by
  let O := (G.nbrs x).filter (fun i => decide (i ∉ R))
  let N := G.missed x R
  have nd : O.Nodup := (G.nbrUnique x).sublist List.filter_sublist
  have nn : N.Nodup := by unfold N missed;rw [p.ext];exact (G.familyND x).sublist List.filter_sublist
  have l : 16 = R.length + O.length := by
    have e := Pivots.diffSum (G.nbrUnique x) h.rn h.rows (fun _ => 1)
    have d := p.deg;unfold deg at d;simpa [constantSum,d,O] using e
  have gram (i) (mi : i ∈ O) (j) (mj : j ∈ O) :
      ip N (G.adj i) (G.adj j) = (decide (i ≠ j)).toNat :=
    h.missGram p (List.mem_filter.mp mi).1 (of_decide_eq_true (List.mem_filter.mp mi).2)
      (List.mem_filter.mp mj).1 (of_decide_eq_true (List.mem_filter.mp mj).2)
  obtain ⟨a,ma⟩ := List.exists_mem_of_ne_nil O (List.length_pos_iff.mp (by omega))
  let T := O.filter (· != a)
  have size : O.length = 1 + T.length := removeLength _ a nd ma
  obtain ⟨b,mb⟩ := List.exists_mem_of_ne_nil T (List.length_pos_iff.mp (by omega))
  have pos : 0 < N.length := by
    have u := gram b (List.mem_filter.mp mb).1 a ma
    have ne : b ≠ a := by simpa using (List.mem_filter.mp mb).2
    cases z : N with
    | nil => simp [z,ip,ne,total] at u
    | cons => simp
  obtain ⟨k,mk⟩ := List.exists_mem_of_ne_nil N (List.length_pos_iff.mp pos)
  let U := fun i => plus (G.adj i) (G.adj a)
  let D := fun i j => U i j ^^ U i k
  have le : T.length ≤ (N.filter (· != k)).length := by
    apply dualBound _ _ (nd.sublist List.filter_sublist) D G.adj
    intro i mi j mj
    have m := (List.mem_filter.mp mj).1
    have ne : j ≠ a := by simpa using (List.mem_filter.mp mj).2
    have z : ip N (fun _ => U i k) (G.adj j) = 0 := by
      cases U i k with
      | false => simp [ip,constantSum]
      | true => simpa [ip] using gram j m j m
    have e : ip N (D i) (G.adj j) = ip (N.filter (· != k)) (D i) (G.adj j) := by
      unfold ip;rw [splitPoint _ k nn mk];simp [D]
    rw [← e];unfold D;rw [ipAdd,z];unfold U plus
    rw [ipAdd,gram i (List.mem_filter.mp mi).1 j m,gram a ma j m]
    by_cases eq : i = j <;> simp [eq,Ne.symm ne]
  have := removeLength N k nn mk
  change 16 ≤ R.length + N.length
  omega


theorem minSize (h : G.Cell x w R B) (p : G.Iso16 x) : 7 ≤ R.length := by
  have large := h.large p.flat
  have parity := h.odd p.flat
  apply Nat.le_of_not_gt; intro lt
  have small : R.length ≤ 5 := by omega
  have := h.missLower p (by omega)
  have := h.count p
  have := p.cap
  let F := G.family x
  let A := F.filter (fun b => decide (3 ≤ G.hits R b))
  have cap : A.length < 16 := by
    rw [← p.deg]
    apply G.cliqueCap p.flat p.conn p.odd (by rw [p.deg];decide) A
      List.filter_sublist.subset ((G.familyND x).sublist List.filter_sublist)
    intro b mb c mc
    have u : 3 ≤ G.hits R b := of_decide_eq_true (List.mem_filter.mp mb).2
    have v : 3 ≤ G.hits R c := of_decide_eq_true (List.mem_filter.mp mc).2
    rw [G.hitRow] at u v
    have t := pigeon R (G.adj b) (G.adj c)
    obtain ⟨y,my,e⟩ := (positiveBit R (fun y => G.adj b y && G.adj c y)).mp (by omega)
    apply (positiveBit _ (fun y => G.adj y b && G.adj y c)).mpr
    exact ⟨y,h.rows my,by rw [G.sym y b,G.sym y c];exact e⟩
  have mass : total F (G.hits R) = R.length * 15 := by
    unfold Graph.hits
    rw [swapTotal F R (fun b y => (G.adj y b).toNat),← constantSum]
    apply totalEq;intro i mi
    have e := G.familyRow (h.row mi)
    rw [← G.regular p.flat p.conn x i,p.deg] at e
    unfold wt at e;unfold F;omega
  have bound : total F (G.hits R) ≤ F.length + B.length + 2*A.length - (G.missed x R).length := by
    have u : total F (G.hits R) + (G.missed x R).length ≤ F.length + B.length + 2*A.length := by
      have l : total F (fun b => (decide (b ∈ B)).toNat) ≤ B.length := by
        rw [← filterSum];apply sizeMono _ _ ((G.familyND x).sublist List.filter_sublist)
        intro b mb;exact of_decide_eq_true (List.mem_filter.mp mb).2
      refine Nat.le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_left l F.length) _)
      have e : F.length = total F (fun _ => 1) := by simp [constantSum]
      rw [e];unfold missed A;rw [p.ext,filterSum,filterSum,← timesSum]
      unfold F
      rw [← total_add,← total_add,← total_add]
      apply sumLe;intro b mb
      have t := h.proper p.flat mb
      by_cases m : b ∈ B
      · have := h.even p.flat m
        by_cases k : 3 ≤ G.hits R b <;> by_cases z : G.hits R b = 0 <;> simp [m,k,z] <;> omega
      by_cases z : G.hits R b = 0
      · simp [z]
      have := h.oddHit p.flat mb m (Nat.pos_of_ne_zero z)
      by_cases k : 3 ≤ G.hits R b <;> simp [m,k,z] <;> omega
    omega
  have := h.square p.flat
  by_cases e : R.length = 3
  · have z : A = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr;intro b mb
      have t := h.proper p.flat (List.mem_filter.mp mb).1
      have u : 3 ≤ G.hits R b := of_decide_eq_true (List.mem_filter.mp mb).2
      omega
    rw [z,List.length_nil] at bound
    unfold F at *;omega
  unfold F at *;omega
end Cell
end PC90318.Graph
