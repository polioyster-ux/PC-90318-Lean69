import Recut
namespace PC90318.Graph
open Walsh Local12 SevenColor
variable {α : Type} {G : Graph α} [DecidableEq α] {x w : α} {R B : List α}
namespace Cell
set_option linter.unusedSectionVars false
theorem colorExists (flat : G.Flat) (cell : G.Cell x w R B) (sz : R.length = 7) :
    let q := fun b => pack G.adj b R
    ∃ D, SevenColor.good D ∧ ∀ z, z ∈ D ↔ z ∈ B.map q := by
  intro q
  have len : B.length = 7 := (cell.square flat).trans sz
  have gram (b) (mb : b ∈ B) (c) (mc : c ∈ B) :
      Fast.both (q b) (q c) % 2 = (decide (b ≠ c)).toNat := by
    unfold q;rw [G.packCommon sz]
    exact cell.gram flat b mb c mc
  have nd : B.Nodup := cell.cn
  have inj : (B.map q).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ nd
    intro b c mb mc ne eq
    have t := gram b mb c mc
    rw [eq,gram c mc c mc] at t
    simp [ne] at t
  have sub : B.map q ⊆ SevenColor.pool := by
    intro z mz;obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mz
    have h : q b < 128 := by have t := packBound G.adj b R;rw [sz] at t;exact t
    have t := gram b mb b mb
    simp [Fast.both] at t
    have ne : q b ≠ 0 := by
      have l := removeLength B b nd mb
      obtain ⟨c,mc⟩ := List.exists_mem_of_ne_nil (B.filter (· != b)) (List.length_pos_iff.mp (by omega))
      obtain ⟨m,n⟩ := List.mem_filter.mp mc
      have p := gram c m b mb
      simp at n
      intro e;simp [e,n,Fast.both] at p
      exact absurd p (by decide)
    simp [SevenColor.pool,h,t,ne]
  have pairs : ∀ b ∈ B.map q, ∀ c ∈ B.map q, b ≠ c → Fast.both b c % 2 = 1 := by
    intro u mu v mv ne
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mu
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp mv
    simp [gram b mb c mc,show b ≠ c from fun e => ne (congrArg q e)]
  obtain ⟨D,g,h⟩ := SevenColor.sound SevenColor.checked _ (by simp [len]) inj sub pairs
  exact ⟨D,g,by simpa using h⟩
theorem paletteMem (flat : G.Flat) (cell : G.Cell x w R B) (sz : R.length = 7)
    {D : List Nat} (matchesD : ∀ z, z ∈ D ↔ z ∈ B.map (fun b => pack G.adj b R))
    {b : α} (mb : b ∈ G.family x) (h : 0 < G.hits R b) :
    pack G.adj b R ∈ palette D := by
  by_cases xb : b ∈ B
  · exact List.mem_append_left _ ((matchesD _).mpr (List.mem_map.mpr
      ⟨b,xb,rfl⟩))
  obtain ⟨bx,p⟩ := G.memFamily.mp mb
  have l := packBound G.adj b R
  rw [sz] at l
  apply List.mem_append_right
  apply List.mem_filter.mpr
  refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr l,by simp [G.packHits sz,cell.oddHit flat mb xb h]⟩,?_⟩
  rw [List.all_eq_true];intro z mz
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp ((matchesD z).mp mz)
  have ne : c ≠ b := by intro e;subst c;contradiction
  have t : Fast.both (pack G.adj b R) (pack G.adj c R) = G.common (G.nbrs x) c b := by
    rw [G.packCommon sz,G.commonSym];exact cell.supp mc (G.adj · b)
  have v : G.common (G.nbrs x) c b = 0 ∨ G.common (G.nbrs x) c b % 2 = 1 :=
    by by_cases k : G.common (G.nbrs x) c b = 0
       · exact .inl k
       · exact .inr (G.overlapOdd flat (cell.mem mc) mb ne (Nat.pos_of_ne_zero k))
  rw [← t] at v
  rcases v with zero|one
  · have u := (fastZero ⟨_,Nat.lt_of_le_of_lt Nat.and_le_left l⟩).mp zero
    dsimp only at u
    simp [SevenColor.ok,u]
  · simp [SevenColor.ok,one]

theorem colorCap (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (cell : G.Cell x w R B) (sz : R.length = 7)
    {D : List Nat} (inc : ∀ b ∈ G.family x, 0 < G.hits R b →
      pack G.adj b R ∈ palette D)
    {i : Nat} {s : Bool} (ok : SevenColor.meet ((palette D).filter (group i s))) :
    total (G.family x) (fun b => (group i s (pack G.adj b R)).toNat) < G.deg x := by
  let q := fun b => pack G.adj b R
  let A := (G.family x).filter (fun b => group i s (q b))
  rw [← filterSum]
  apply G.cliqueCap flat conn odd (Nat.lt_of_lt_of_le cell.rp (sizeMono _ _ cell.rn cell.rows)) A
    List.filter_sublist.subset ((G.familyND x).sublist List.filter_sublist)
  have inside (b) (mb : b ∈ A) : q b ∈ (palette D).filter (group i s) := by
    obtain ⟨m,h⟩ := List.mem_filter.mp mb
    refine List.mem_filter.mpr ⟨inc b m ?_,h⟩
    simp [q,group,G.packHits sz] at h;omega
  intro b mb c mc
  rw [SevenColor.meet,List.all_eq_true] at ok
  have t := List.all_eq_true.mp (ok _ (inside b mb)) _ (inside c mc)
  have h : q b < 128 := by unfold q;have := packBound G.adj b R;rw [sz] at this;exact this
  have p : 0 < Fast.both (q b) (q c) := by
    apply Nat.pos_of_ne_zero;intro e
    have := (fastZero ⟨_,Nat.lt_of_le_of_lt Nat.and_le_left h⟩).mp e
    dsimp only at this;simp [this] at t
  unfold q at p; rw [G.packCommon sz] at p
  obtain ⟨y,my,u⟩ := (positiveBit _ (fun y => G.adj y b && G.adj y c)).mp p
  exact (positiveBit _ (fun y => G.adj y b && G.adj y c)).mpr ⟨y,cell.rows my,u⟩

theorem colorBound (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (cell : G.Cell x w R B) (sz : R.length = 7) :
    3 * G.deg x ≤ ((G.family x).filter (mix G.adj R)).length + 17 := by
  obtain ⟨D,g,eq⟩ := colorExists flat cell sz
  unfold SevenColor.good at g
  dsimp only at g
  obtain ⟨i,_,u⟩ := List.any_eq_true.mp g
  have inc := fun b mb => paletteMem flat cell sz eq (b := b) mb

  simp only [Bool.and_eq_true] at u
  have t := colorCap flat conn odd cell sz inc u.1
  have f := colorCap flat conn odd cell sz inc u.2

  let S := (G.family x).filter (mix G.adj R)
  let F := G.family x
  let q := fun b => pack G.adj b R
  have count (L : List α) : total F (fun b => (decide (b ∈ L)).toNat) ≤ L.length := by
    rw [← filterSum]
    apply sizeMono _ _ ((G.familyND x).sublist List.filter_sublist)
    intro b mb;exact of_decide_eq_true (List.mem_filter.mp mb).2
  have sum : total F (G.hits R) ≤
      total F (fun b => (decide (b ∈ S)).toNat) +
      2 * total F (fun b => (decide (b ∈ B)).toNat) +
      2 * total F (fun b => (group i true (q b)).toNat) +
      2 * total F (fun b => (group i false (q b)).toNat) := by
    rw [← timesSum,← timesSum,← timesSum,← total_add,← total_add,← total_add]
    apply sumLe;intro b mb
    by_cases h : 0 < G.hits R b
    · have l := G.hitLe R b
      have pk : Fast.fast (q b) = G.hits R b := G.packHits sz b
      have len : R.length = 7 := sz
      have budget : (G.hits R b % 2 = 0 ∧ b ∈ B) ∨
          (G.hits R b % 2 = 1 ∧ b ∈ S ∧ G.hits R b < 7) := by
        by_cases xb : b ∈ B
        · exact .inl ⟨cell.even flat xb,xb⟩
        have p := cell.oddHit flat mb xb h
        have on : mix G.adj R b = true := by
          have e := mixEval G.adj R b
          change _ = G.hits R b % 2 at e
          rw [p] at e;simpa using e
        exact .inr ⟨p,List.mem_filter.mpr ⟨mb,on⟩,by rw [← sz];exact cell.proper flat mb⟩
      rcases budget with ⟨p,m⟩|⟨p,m,l⟩ <;>
        cases e : bit i (q b) <;> by_cases k : 5 ≤ G.hits R b <;> by_cases d : 3 ≤ G.hits R b <;> simp [group,pk,e,m,k,d] <;> omega
    · omega
  have mass : total F (G.hits R) = R.length * (G.deg x - 1) := by
    unfold Graph.hits
    rw [swapTotal F R (fun b y => (G.adj y b).toNat),← constantSum]
    apply totalEq;intro y my
    have e := G.familyRow (cell.row my)
    rw [← G.regular flat conn x y] at e
    unfold wt at e;unfold F;omega
  have := count S
  have := count B
  have len : B.length = 7 := (cell.square flat).trans sz
  unfold q S F at *
  rw [sz] at mass
  omega

#print axioms colorBound
end Cell
end PC90318.Graph



