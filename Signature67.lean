import Quotient67
namespace PC90318.Graph
open Walsh Pivots
variable {α : Type} {G : Graph α} [DecidableEq α] {x w : α} {R B : List α}
namespace Cell
theorem complete (h : G.Cell x w R B) (p : G.Iso16 x) : G.inside2 x w ⊆ B := by
  intro b m;apply Classical.byContradiction;intro n
  obtain ⟨S,C,k,v⟩ := p.atCell h.no m
  exact p.noTwo h k (h.apart k v n)

theorem size (h : G.Cell x w R B) (p : G.Iso16 x) : (G.inside2 x w).length = R.length := by
  rw [← h.square p.flat]
  exact Nat.le_antisymm (sizeMono _ _ ((G.familyND x).sublist List.filter_sublist) (h.complete p))
    (sizeMono _ _ h.cn (fun _ m => List.mem_filter.mpr ⟨h.mem m,h.flip.row m⟩))

theorem upperSize (h : G.Cell x w R B) (p : G.Iso16 x) : R.length ≤ 13 := by
  have l := sizeMono _ _ h.rn h.rows;rw [p.reg] at l
  have := h.odd p.flat
  apply Nat.le_of_not_gt;intro bad
  let O := (G.nbrs x).filter (fun i => decide (i ∉ R))
  have ol : O.length = 1 := by
    have e := Pivots.diffSum (G.nbrUnique x) h.rn h.rows (fun _ => 1)
    simp only [constantSum,Nat.mul_one,p.reg] at e
    unfold O;omega
  obtain ⟨i,eq⟩ := List.length_eq_one_iff.mp ol
  have mi : i ∈ O := by simp [eq]
  have sub : (G.family x).filter (fun b => decide (b ∉ B)) ⊆ (G.family x).filter (G.adj i) := by
    intro b m
    obtain ⟨mb,nb⟩ := List.mem_filter.mp m
    refine List.mem_filter.mpr ⟨mb,?_⟩
    have t := G.hitsNbr x b
    unfold Graph.hits at t
    rw [Pivots.diffSum (G.nbrUnique x) h.rn h.rows] at t
    change G.hits R b + G.hits O b = G.codeg x b at t
    rw [eq] at t
    have u : G.hits [i] b = (G.adj i b).toNat := by simp [Graph.hits,total]
    rw [u] at t
    have v := G.memFamily.mp mb
    have := p.flat.1 _ _ v.1.symm
    cases e : G.adj i b with
    | true => rfl
    | false =>
      rw [e,Bool.toNat_false] at t
      have := h.oddHit p.flat mb (of_decide_eq_true nb) (by omega)
      omega
  have u := sizeMono _ _ ((G.familyND x).sublist List.filter_sublist) sub
  have t := G.familyRow (G.memNbr.mp (List.mem_filter.mp mi).1)
  unfold wt at t;rw [← filterSum,← G.regular p.flat p.conn x i,p.deg] at t
  have d := Pivots.diffSum (G.familyND x) h.cn (show B ⊆ G.family x from fun _ m => h.mem m) (fun _ => 1)
  simp only [constantSum,Nat.mul_one,h.square p.flat] at d
  have := p.big;omega
end Cell

def shape67 (G : Graph α) (x w : α) (R : List α) : Prop :=
  ∀ i ∈ G.nbrs x, ∀ j ∈ G.nbrs x, i ≠ j →
    G.probe x i j (G.adj w) = (decide (i ∈ R ∧ j ∈ R)).toNat

namespace Iso16
theorem shape (p : G.Iso16 x) (no : G.adj x w = false) :
    ∃ R, G.shape67 x w R ∧ R.Nodup ∧ R ⊆ G.nbrs x ∧ R.length ≤ 13 ∧
      (G.inside2 x w).length = R.length := by
  have ev (i j) : G.probe x i j (G.adj w) = G.triple i j w % 2 := by
    unfold probe ip triple meet;rw [G.sym w x,no]
    simp only [Bool.toNat_false,Nat.add_zero,Nat.mod_mod]
    congr 1;apply totalEq;intro b _;rw [Bool.and_comm (G.adj w b)]
  have zero {i j} (mi : i ∈ G.nbrs x) (none : ∀ b ∈ G.inside2 x w, G.adj i b = false) :
      G.probe x i j (G.adj w) = 0 := by
    rw [ev,G.tripleIP,totalEq (g := fun _ => 0) (by
      intro b mb
      have wb := G.memNbr.mp mb
      have n : b ≠ x := by intro e;subst b;rw [G.sym,no] at wb;contradiction
      have off := Bool.eq_false_iff.mpr (fun f => Bool.noConfusion (f.symm.trans
        (none b (List.mem_filter.mpr ⟨G.inFamily n (G.memNbr.mp mi) (G.rev f),wb⟩))))
      simp [off]),constantSum];simp
  by_cases e : G.inside2 x w = []
  · refine ⟨[],?_,by simp,by simp,by simp,by simp [e]⟩
    intro i mi j _ _;simp [zero (j := j) mi (by simp [e])]
  obtain ⟨b,mb⟩ := List.exists_mem_of_ne_nil _ e
  obtain ⟨R,B,h,_⟩ := p.atCell no mb
  refine ⟨R,?_,h.rn,h.rows,h.upperSize p,h.size p⟩
  intro i mi j mj ne
  by_cases m : i ∈ R
  · have t := h.linkTest p.flat m mj
    have iw : i ≠ w := by intro q;subst i;have := G.memNbr.mp mi;rw [no] at this;contradiction
    simpa [test,ne,iw,no,m,ev] using t
  simp [m,zero (j := j) mi (fun _ t => h.off mi m (h.complete p t))]


variable {a u v : α}
theorem detects (p : G.Iso16 x) (eq : G.clean x a u = G.clean x a v)
    (nu : G.adj x u = false) (nv : G.adj x v = false)
    {i j : α} (mi : i ∈ G.nbrs x) (mj : j ∈ G.nbrs x) (ij : i ≠ j)
    (onU : G.probe x i j (G.adj u) = 1) : G.probe x i j (G.adj v) = 1 := by
  obtain ⟨R,r,_⟩ := p.shape nu
  obtain ⟨S,s,n,sub,l,_⟩ := p.shape nv
  rw [r i mi j mj ij] at onU
  simp at onU
  rw [s i mi j mj ij]
  apply Classical.byContradiction;intro bad
  have ex : ∃ k ∈ G.nbrs x, k ∉ S ∧ j ≠ k ∧ k ≠ i := by
    apply Classical.byContradiction;intro no
    have le := sizeMono _ (i::j::S) (G.nbrUnique x) (by
      intro k mk
      by_cases a : k = i
      · simp [a]
      by_cases b : j = k
      · simp [b]
      have m : k ∈ S := Classical.byContradiction fun z => no ⟨k,mk,z,b,a⟩
      simp [m])
    rw [p.reg,List.length_cons,List.length_cons] at le;omega
  obtain ⟨k,mk,nk,jk,ki⟩ := ex
  have t := p.triangle eq mi mj mk ij jk ki
  rw [r i mi j mj ij,r j mj k mk jk,r k mk i mi ki,
    s i mi j mj ij,s j mj k mk jk,s k mk i mi ki] at t
  have off : ¬ (i ∈ S ∧ j ∈ S) := by simpa using bad
  by_cases m : k ∈ R <;> simp [onU,m,nk,off] at t

theorem inject (p : G.Iso16 x) (eq : G.clean x a u = G.clean x a v)
    (nu : G.adj x u = false) (nv : G.adj x v = false) (ha : G.adj x a) : u = v := by
  have e : G.correction x a u = G.correction x a v := by
    apply List.filter_congr;intro i mi
    obtain ⟨m,n⟩ := List.mem_filter.mp mi
    have ne : a ≠ i := Ne.symm (show i ≠ a by simpa using n)
    exact decide_eq_decide.mpr ⟨p.detects eq nu nv (G.memNbr.mpr ha) m ne,
      p.detects eq.symm nv nu (G.memNbr.mpr ha) m ne⟩
  have twin (i) : G.adj u i = G.adj v i := by
    unfold clean at eq;rw [e] at eq
    have t := congrFun eq i
    unfold plus at t
    cases z : mix G.adj (G.correction x a v) i <;> simp [z] at t <;> exact t
  apply Classical.byContradiction;intro ne
  obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil (G.nbrs u) (List.length_pos_iff.mp (by rw [p.reg];decide))
  have l := G.noTwins p.flat ne (G.memNbr.mp m) (by rw [← twin];exact G.memNbr.mp m)
    (by rw [← G.regular p.flat p.conn x i,p.deg];decide)
  apply Nat.ne_of_lt l
  rw [← G.hitsNbr,G.hitRow,← filterSum,List.filter_eq_self.mpr (by intro j mj;rw [← twin];exact G.memNbr.mp mj)]
  rfl
#print axioms inject
end Iso16
end PC90318.Graph

