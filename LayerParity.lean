import LargeLayer
namespace PC90318.Graph
open Walsh
variable {α : Type} {G : Graph α} [DecidableEq α] {x w : α} {R B S C : List α}

def inside2 (G : Graph α) (x w : α) := (G.family x).filter (G.adj w)
namespace Iso16
theorem reg (p : G.Iso16 x) (y) : (G.nbrs y).length = 16 := (G.regular p.flat p.conn y x).trans p.deg
theorem both (p : G.Iso16 x) (h : G.Cell x w R B) (k : G.Cell x w S C)
    (dis : ∀ i ∈ S, i ∉ R) :
    G.nbrs w ⊆ G.inside2 x w ∧ ∀ i ∈ G.nbrs x, i ∈ S ++ R := by
  have n : (S ++ R).Nodup := by
    rw [List.Nodup,List.pairwise_append]
    exact ⟨k.rn,h.rn,fun i m j t e => dis i m (e.symm ▸ t)⟩
  have sub : S ++ R ⊆ G.nbrs x := fun _ m => (List.mem_append.mp m).elim (fun a => k.rows a) (fun a => h.rows a)
  have size := h.unionSize k p dis
  have n' : (C ++ B).Nodup := by
    rw [List.Nodup,List.pairwise_append]
    refine ⟨k.cn,h.cn,?_⟩
    intro b m c t e;subst c
    obtain ⟨i,xi,bi,_⟩ := h.dual b t b t
    have v := G.memNbr.mpr xi
    exact dis i ((k.closed i v b (k.cols m) (G.rev bi)).mpr m)
      ((h.closed i v b (h.cols t) (G.rev bi)).mpr t)
  have sub' : C ++ B ⊆ G.nbrs w := fun _ m => (List.mem_append.mp m).elim (fun a => k.cols a) (fun a => h.cols a)
  refine ⟨?_,fun _ m => sizeEqSubset n sub (by rw [List.length_append,p.reg];omega) m⟩
  intro b mb
  have t := sizeEqSubset n' sub' (by rw [List.length_append,p.reg,h.square p.flat,k.square p.flat];omega) mb
  exact List.mem_filter.mpr ⟨(List.mem_append.mp t).elim (fun a => k.mem a) (fun a => h.mem a),G.memNbr.mp mb⟩

theorem atCell (p : G.Iso16 x) (no : G.adj x w = false) {b} (m : b ∈ G.inside2 x w) :
    ∃ R B, G.Cell x w R B ∧ b ∈ B := by
  obtain ⟨mb,wb⟩ := List.mem_filter.mp m
  have t := (G.memFamily.mp mb).2;rw [← G.hitsNbr] at t
  obtain ⟨a,ma,e⟩ := G.hitsPos.mp t
  obtain ⟨R,B,h,_,v⟩ := G.makeCell p.flat no (G.memNbr.mp ma) wb e
  exact ⟨R,B,h,v⟩

theorem evenFull (p : G.Iso16 x) (no : G.adj x w = false)
    (ev : (G.inside2 x w).length % 2 = 0) {b} (m : b ∈ G.inside2 x w) :
    G.nbrs w ⊆ G.inside2 x w := by
  obtain ⟨R,B,h,_⟩ := p.atCell no m
  by_cases all : G.inside2 x w ⊆ B
  · have u : B ⊆ G.inside2 x w := fun _ t => List.mem_filter.mpr ⟨h.mem t,h.flip.row t⟩
    have := sizeMono _ _ h.cn u
    have := sizeMono _ _ ((G.familyND x).sublist List.filter_sublist) all
    have := h.flip.odd p.flat;unfold inside2 at *;omega
  apply Classical.byContradiction;intro bad
  apply all;intro c mc
  apply Classical.byContradiction;intro nc
  obtain ⟨S,C,k,v⟩ := p.atCell no mc
  exact bad (p.both h k (h.apart k v nc)).1

theorem parity (p : G.Iso16 x) (h : G.Cell x w R B) (k : G.Cell x w S C)
    (dis : ∀ i ∈ S, i ∉ R) (y : α) :
    (G.inside2 x y).length % 2 = (G.adj x y).toNat := by
  obtain ⟨full,all⟩ := p.both h k dis
  have expr (b) : (G.adj w b ^^ mix G.adj R b) = decide (b = x ∨ b ∈ G.family x) := by
    have e := mixEval G.adj R b
    change _ = G.hits R b % 2 at e
    by_cases bx : b = x
    · subst b
      have t : G.hits R x = R.length := by
        unfold hits;rw [totalEq (g := fun _ => 1) (by intro i m;simp [G.rev (h.row m)]),constantSum,Nat.mul_one]
      rw [t,h.odd p.flat] at e
      simp [show mix G.adj R x = true by simpa using e,G.sym w x,h.no]
    by_cases wb : G.adj w b
    · have mb := (List.mem_filter.mp (full (G.memNbr.mpr wb))).1
      have z : G.hits R b % 2 = 0 := by
        by_cases t : 0 < G.hits R b
        · exact h.even p.flat (h.has wb t)
        omega
      rw [z] at e;simp [wb,mb,show mix G.adj R b = false by simpa using e]
    by_cases mb : b ∈ G.family x
    · have t : 0 < G.hits R b := by
        apply Nat.pos_of_ne_zero;intro z
        have r := (G.memFamily.mp mb).2
        have ev := p.flat.1 _ _ (Ne.symm bx)
        have eq : G.codeg x b = G.hits S b := by
          rw [← G.hitsNbr];unfold hits
          have sub : S ⊆ G.nbrs x := k.rows
          rw [Pivots.diffSum (G.nbrUnique x) k.rn sub]
          rw [totalEq (L := (G.nbrs x).filter (fun i => decide (i ∉ S))) (g := fun _ => 0) (by
            intro i mi;obtain ⟨m,n⟩ := List.mem_filter.mp mi
            have mr := (List.mem_append.mp (all i m)).resolve_left (of_decide_eq_true n)
            have off := Bool.eq_false_iff.mpr (fun f => Nat.ne_of_gt (G.hitsPos.mpr ⟨i,mr,f⟩) z)
            simp [off]),constantSum,Nat.mul_zero,Nat.add_zero]
        rw [eq] at r ev
        have := k.oddHit p.flat mb (fun m => wb (k.flip.row m)) r;omega
      rw [h.oddHit p.flat mb (fun m => wb (h.flip.row m)) t] at e
      simp [wb,mb,show mix G.adj R b = true by simpa using e]
    have z : G.hits R b = 0 := by
      apply Nat.eq_zero_of_not_pos;intro t
      obtain ⟨i,m,f⟩ := G.hitsPos.mp t
      exact mb (G.inFamily bx (h.row m) (G.rev f))
    rw [z] at e;simp [wb,bx,mb,show mix G.adj R b = false by simpa using e]
  have orth : ip G.V (fun b => G.adj w b ^^ mix G.adj R b) (G.adj y) = 0 := by
    rw [ipAdd,mixIP]
    simp [G.rowsOrth p.flat p.conn p.odd,constantSum]
  unfold ip at orth
  have eq : total G.V (fun b => ((G.adj w b ^^ mix G.adj R b) && G.adj y b).toNat) =
      (G.adj x y).toNat + (G.inside2 x y).length := by
    unfold inside2 family
    have t : (G.adj x y).toNat = total G.V (fun b => if b = x then (G.adj x y).toNat else 0) := by
      rw [splitPoint _ x G.unique (G.complete x)]
      rw [totalEq (L := G.V.filter (· != x)) (g := fun _ => 0) (by
        intro i mi;have n : i ≠ x := by simpa using (List.mem_filter.mp mi).2
        simp [n]),constantSum];simp
    rw [filterSum,sumFiltered,t,← total_add]
    apply totalEq;intro b _;rw [expr]
    by_cases q : b = x
    · subst b;simp [G.sym y x]
    simp [G.memFamily,q];split <;> simp_all only [decide_true,decide_false,Bool.true_and,Bool.false_and,Bool.toNat_false]
  rw [eq] at orth
  cases t : G.adj x y <;> simp [t] at orth ⊢ <;> omega



theorem noTwo (p : G.Iso16 x) (h : G.Cell x w R B) (k : G.Cell x w S C)
    (dis : ∀ i ∈ S, i ∉ R) : False := by
  let A := fun y => y = x ∨ y ∈ G.family x
  have adjA {y z} (e : G.adj y z) (m : A z) : ∀ t, G.adj y t → A t := by
    intro t yt
    by_cases xy : G.adj x y
    · by_cases eq : t = x
      · exact .inl eq
      exact .inr (G.inFamily eq xy (G.rev yt))
    rcases m with rfl|mz
    · exact False.elim (xy (G.rev e))
    have no := Bool.eq_false_iff.mpr xy
    have ev := p.parity h k dis y;rw [no] at ev
    exact .inr (List.mem_filter.mp (p.evenFull no ev (List.mem_filter.mpr ⟨mz,e⟩) (G.memNbr.mpr yt))).1
  have independent {y z} (e : G.adj y z) (a : A y) : ¬ A z := by
    intro b
    have nf {t} (m : A t) : G.adj x t = false := by
      rcases m with rfl|m
      · exact G.loopless _
      rw [← p.ext] at m;exact (G.memExt.mp m).2.1
    have u := nf a
    rcases a with rfl|a
    · rw [nf b] at e;contradiction
    have v := (G.memFamily.mp a).2;rw [← G.hitsNbr] at v
    obtain ⟨i,m,iy⟩ := G.hitsPos.mp v
    have s := nf (adjA e b i (G.rev iy))
    rw [G.memNbr.mp m] at s;contradiction
  have cover (y) : A y ∨ ∀ t, G.adj y t → A t := by
    suffices ∀ z, G.Walk z y → A z → A y ∨ ∀ t, G.adj y t → A t from this x (p.conn x y) (.inl rfl)
    intro z walk
    induction walk with
    | refl => exact fun m => .inl m
    | step _ e ih =>
      intro m;rcases ih m with u|u
      · exact .inr (adjA (G.rev e) u)
      exact .inl (u _ e)
  classical
  let f := fun y => (decide (A y)).toNat
  have pair (y) (z) (e : G.adj y z) : f y + f z = 1 := by
    by_cases m : A y
    · simp [f,m,independent e m]
    simp [f,m,(cover y).resolve_left m z e]
  have sum (y) : total G.V (fun z => (G.adj y z).toNat * f z) + 16 * f y = 16 := by
    have d : total G.V (fun z => (G.adj y z).toNat) = 16 := (G.degTotal y).symm.trans (p.reg y)
    rw [← d,Nat.mul_comm _ (f y),← timesSum,← total_add]
    apply totalEq;intro z _
    cases e : G.adj y z with
    | false => simp
    | true => simpa [Nat.add_comm] using pair y z e
  have eq := totalEq (L := G.V) (f := fun y => total G.V (fun z => (G.adj y z).toNat * f z) + 16 * f y)
    (g := fun _ => 16) (fun y _ => sum y)
  rw [total_add,swapTotal G.V G.V (fun y z => (G.adj y z).toNat * f z),constantSum,
    totalEq (g := fun z => 16 * f z) (by
      intro z _
      have d : total G.V (fun y => (G.adj z y).toNat) = 16 := (G.degTotal z).symm.trans (p.reg z)
      dsimp;rw [← d,Nat.mul_comm _ (f z),← timesSum];apply totalEq;intro y _;rw [G.sym y z,Nat.mul_comm]),
    timesSum] at eq
  have := p.odd;omega
#print axioms noTwo
end Iso16
end PC90318.Graph

