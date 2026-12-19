import TwoCells
namespace PC90318.Graph
open Walsh
variable {α : Type} {G : Graph α} [DecidableEq α] {x : α}
namespace Iso16
theorem single (p : G.Iso16 x) {i : α} (mi : i ∈ G.nbrs x) : G.OddCut x [i] :=
  G.singleCut (List.mem_filter.mpr ⟨mi,by simp [p.iso i mi]⟩)

theorem gap (p : G.Iso16 x) {b : α} (mb : b ∈ G.family x) :
    ∃ i ∈ G.nbrs x, G.adj i b = false := by
  obtain ⟨n,t⟩ := G.memFamily.mp mb
  rw [← G.hitsNbr] at t
  obtain ⟨y,my,e⟩ := G.hitsPos.mp t
  have l := G.noTwins p.flat n.symm (G.memNbr.mp my) (G.rev e)
    (by rw [← G.regular p.flat p.conn x y,p.deg];decide)
  apply Classical.byContradiction;intro no
  apply Nat.ne_of_lt l
  rw [← G.hitsNbr];unfold hits Graph.deg
  rw [totalEq (g := fun _ => 1) (by
    intro i mi;cases h : G.adj i b with
    | true => rfl
    | false => exact False.elim (no ⟨i,mi,h⟩)),constantSum,Nat.mul_one]

theorem big (p : G.Iso16 x) : 30 < (G.family x).length := by
  have d := p.deg;unfold Graph.deg at d
  obtain ⟨a,ma⟩ := List.exists_mem_of_ne_nil (G.nbrs x) (List.length_pos_iff.mp (by omega))
  have sz := removeLength _ a (G.nbrUnique x) ma
  obtain ⟨l,ml⟩ := List.exists_mem_of_ne_nil ((G.nbrs x).filter (· != a)) (List.length_pos_iff.mp (by omega))
  have low := G.familyDimension p.flat p.conn p.odd (G.memNbr.mp ma)
    (G.memNbr.mp (List.mem_filter.mp ml).1) (Ne.symm (show l ≠ a by simpa using (List.mem_filter.mp ml).2))
    (B := []) (by trivial) (by simp)
  have pair : ∃ b ∈ G.family x, ∃ c ∈ G.family x, G.common (G.nbrs x) b c = 0 := by
    apply Classical.byContradiction;intro no
    have := G.cliqueCap p.flat p.conn p.odd (x := x) (by rw [p.deg];decide)
      _ (List.Subset.refl _) (G.familyND x) (fun b mb c mc => Nat.pos_of_ne_zero (fun e => no ⟨b,mb,c,mc,e⟩))
    simp [p.deg] at this low;omega
  obtain ⟨b,mb,c,mc,z⟩ := pair
  have off (i) (mi : i ∈ G.nbrs x) : ¬ (G.adj i b ∧ G.adj i c) := by
    intro e
    have t : 0 < G.common (G.nbrs x) b c :=
      (positiveBit _ (fun j => G.adj j b && G.adj j c)).mpr ⟨i,mi,by simp [e]⟩
    omega
  have no : ∃ k ∈ G.nbrs x, G.adj k b = false ∧ G.adj k c = false := by
    apply Classical.byContradiction;intro bad
    apply G.noComplement p.flat p.conn p.odd (x := x) (b := b) (c := c)
    refine ⟨mb,mc,?_⟩;intro i mi
    have u := off i mi
    have v : ¬ (G.adj i b = false ∧ G.adj i c = false) := fun h => bad ⟨i,mi,h⟩
    rw [G.sym b i,G.sym c i]
    cases f : G.adj i b <;> cases g : G.adj i c <;> simp [f,g] at u v ⊢
  obtain ⟨k,mk,kb,kc⟩ := no
  have hit {y} (m : y ∈ G.family x) := G.hitsPos.mp (show 0 < G.hits (G.nbrs x) y by
    rw [G.hitsNbr];exact (G.memFamily.mp m).2)
  obtain ⟨i,mi,ib⟩ := hit mb
  obtain ⟨j,mj,jc⟩ := hit mc
  have ic := Bool.eq_false_iff.mpr (fun f => off i mi ⟨ib,f⟩)
  have jb := Bool.eq_false_iff.mpr (fun f => off j mj ⟨f,jc⟩)
  have q : G.OddCut x [i,j,k] := G.mergeCuts (p.single mi) (p.single mj) (p.single mk)
  have pr : G.proj x b c = false := by
    have t := G.projEval x b c;unfold ip at t
    rw [totalEq (g := fun y => (G.adj y b && G.adj y c).toNat)
      (by intro y _;rw [G.sym b y,G.sym c y])] at t
    unfold common at z;rw [z] at t;simpa using t
  have w := G.widePair p.flat p.conn p.odd q (G.memNbr.mp ma) (b := b) (d := c)
    (by simp [selected,p.ext,mb,mix,plus,zeroV,ib,jb,kb])
    (by simp [selected,p.ext,mc,mix,plus,zeroV,ic,jc,kc])
    (by intro e;rw [e] at jc;exact Bool.noConfusion (jb.symm.trans jc)) pr
  obtain ⟨C,_,seed,ok,bal⟩ := G.balanced _ q (G.exterior x) (by
    intro y my
    obtain ⟨U,u,f⟩ := G.cutAt p.flat (G.memExt.mp my)
    rw [p.ext] at my
    obtain ⟨r,mr,e⟩ := p.gap my
    exact ⟨U,[r],u,p.single mr,f,by simp [mix,plus,zeroV,e]⟩)
  have le := strictSum C (G.cost x) (G.deg x)
    (fun R m => (G.width p.flat p.conn p.odd (ok R m)).1) ⟨_,seed,by unfold cost;omega⟩
  unfold cost selected at le
  simp only [filterSum] at le
  rw [total_add,constantSum,Nat.mul_one,swapTotal C (G.exterior x)
    (fun R b => (mix G.adj R b).toNat),p.deg] at le
  have eq := totalEq (L := G.exterior x) (g := fun _ => C.length)
    (f := fun b => 2 * total C (fun R => (mix G.adj R b).toNat)) bal
  rw [timesSum,constantSum,p.ext] at eq
  rw [p.ext] at le
  apply Nat.lt_of_not_ge;intro bad
  have := Nat.mul_le_mul_right C.length bad
  omega
end Iso16
end PC90318.Graph

