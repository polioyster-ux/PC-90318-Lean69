import Eight
namespace PC90318.Graph
open Walsh
variable {α : Type} (G : Graph α) [DecidableEq α]

def Bridge (w i j : α) : Prop := ∃ b, G.adj w b ∧ G.adj i b ∧ G.adj j b

omit [DecidableEq α] in
theorem bridgeFlip {w i j : α} (e : G.Bridge w i j) : G.Bridge w j i := by
  obtain ⟨b,h,u,v⟩ := e
  exact ⟨b,h,v,u⟩

theorem bridgeTrans (flat : G.Flat) {x w i k j : α} (no : G.adj x w = false)
    (xi : G.adj x i) (xk : G.adj x k) (xj : G.adj x j)
    (a : G.Bridge w i k) (d : G.Bridge w k j) : G.Bridge w i j := by
  obtain ⟨b,wb,ib,kb⟩ := a
  obtain ⟨c,wc,kc,jc⟩ := d
  by_cases ij : i = j
  · subst j;exact ⟨b,wb,ib,ib⟩
  have iw : i ≠ w := by intro e;subst i;rw [xi] at no;contradiction
  have jw : j ≠ w := by intro e;subst j;rw [xj] at no;contradiction
  have h := (flat.2 x i b w i k xi (G.rev wb) xi (G.rev ib) xk (G.rev kb)).trans
    (flat.2 x i c w k j xi (G.rev wc) xk (G.rev kc) xj (G.rev jc))
  have t : G.triple i i w = G.codeg i w := by simp [triple,codeg]
  simp [test,no,iw,jw,Ne.symm ij,t] at h
  have p : 0 < G.triple j i w := by have := flat.1 i w iw;omega
  obtain ⟨f,_,hf⟩ := (positiveBit G.V (fun z => G.adj j z && G.adj i z && G.adj w z)).mp p
  simp only [Bool.and_eq_true] at hf
  exact ⟨f,hf.2,hf.1.2,hf.1.1⟩

theorem outsideCommon (flat : G.Flat) {x b c : α}
    (mb : b ∈ G.family x) (mc : c ∈ G.family x) (ne : b ≠ c)
    (p : 0 < G.common (G.nbrs x) b c) :
    ∃ w, G.adj x w = false ∧ G.adj w b ∧ G.adj w c := by
  apply Classical.byContradiction;intro no
  have h := G.overlapOdd flat mb mc ne p
  have e : G.common (G.nbrs x) b c = G.codeg b c := by
    unfold common codeg
    rw [G.sumNbr x (fun y => G.adj y b && G.adj y c)]
    apply totalEq;intro y _
    rw [G.sym b y,G.sym c y]
    cases a : G.adj x y
    · have z : (G.adj y b && G.adj y c) = false := by
        apply Bool.eq_false_iff.mpr;intro u
        exact no ⟨y,a,(Bool.and_eq_true _ _).mp u⟩
      simp [z]
    · simp
  rw [e,flat.1 b c ne] at h;contradiction


theorem noDisjointPairs (flat : G.Flat) {x b c : α}
    (mb : b ∈ G.family x) (mc : c ∈ G.family x) (ne : b ≠ c)
    (p : 0 < G.common (G.nbrs x) b c)
    {u v : α} (mu : u ∈ G.family x) (mv : v ∈ G.family x)
    (tu : G.codeg x u = 2) (tv : G.codeg x v = 2)
    (su : G.supp x u ⊆ G.supp x b ++ G.supp x c)
    (sv : G.supp x v ⊆ G.supp x b ++ G.supp x c) :
    0 < G.common (G.nbrs x) u v := by
  obtain ⟨w,no,wb,wc⟩ := G.outsideCommon flat mb mc ne p
  obtain ⟨k,mk,hk⟩ := (positiveBit (G.nbrs x) (fun z => G.adj z b && G.adj z c)).mp p
  obtain ⟨kb,kc⟩ := (Bool.and_eq_true _ _).mp hk
  have xk := G.memNbr.mp mk
  have rev : G.adj w x = false := by rw [G.sym,no]
  have bc : G.Bridge x c b := ⟨k,xk,G.rev kc,G.rev kb⟩
  have force (a) (ma : a ∈ G.family x) (ta : G.codeg x a = 2)
      (sa : G.supp x a ⊆ G.supp x b ++ G.supp x c) :
      G.adj w a ∧ G.Bridge x a b := by
    have ax := (G.memFamily.mp ma).1
    obtain ⟨i,_,hi⟩ := (positiveBit G.V (fun z => G.adj x z && G.adj a z)).mp
      (G.memFamily.mp ma).2
    obtain ⟨xi,ai⟩ := (Bool.and_eq_true _ _).mp hi
    obtain ⟨j,ji,xj,aj⟩ := G.another flat ax.symm xi ai
    have link (z) (xz : G.adj x z) (az : G.adj a z) : G.Bridge w z k := by
      rcases List.mem_append.mp (sa (G.memSupp.mpr ⟨xz,az⟩)) with m|m
      · exact ⟨b,wb,G.rev (G.memSupp.mp m).2,kb⟩
      · exact ⟨c,wc,G.rev (G.memSupp.mp m).2,kc⟩
    obtain ⟨f,wf,if',jf⟩ := G.bridgeTrans flat no xi xk xj (link i xi ai)
      (G.bridgeFlip (link j xj aj))
    have two := G.pairSmall flat ma xi xj ai aj ji.symm ta
    have fx : f ≠ x := by intro e;subst f;rw [wf] at rev;contradiction
    have fa := (G.uniqueOther two (G.rev xi) (G.rev xj) (G.rev ai) (G.rev aj) ax if' jf).resolve_left fx
    subst f
    refine ⟨wf,?_⟩
    rcases List.mem_append.mp (sa (G.memSupp.mpr ⟨xi,ai⟩)) with m|m
    · exact ⟨i,xi,ai,(G.memSupp.mp m).2⟩
    · exact G.bridgeTrans flat rev wf wc wb ⟨i,xi,ai,(G.memSupp.mp m).2⟩ bc
  obtain ⟨wu,ub⟩ := force u mu tu su
  obtain ⟨wv,vb⟩ := force v mv tv sv
  obtain ⟨z,xz,uz,vz⟩ := G.bridgeTrans flat rev wu wb wv ub (G.bridgeFlip vb)
  exact (positiveBit _ (fun z => G.adj z u && G.adj z v)).mpr
    ⟨z,G.memNbr.mpr xz,by simp [G.rev uz,G.rev vz]⟩

#print axioms noDisjointPairs
end PC90318.Graph
