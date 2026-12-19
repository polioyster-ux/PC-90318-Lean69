import SixLoads
namespace PC90318.Graph
open Walsh
variable {α : Type} {G : Graph α} [DecidableEq α] {x a b : α} {U V W Q : List α}
set_option linter.unusedSectionVars false

namespace Ten

theorem impossible (p : G.Ten x a b) : False := by
  obtain ⟨U,V,W,Q,r⟩ := p.ordered
  obtain ⟨lo,hi,low,high,cost⟩ := p.finalCase r
  let J := G.freq6 x (G.both x a b)
  by_cases sm : (G.block x a).length ≤ 3
  · have l : total (G.low6 x Q) J ≤ 2*11 := by
      rw [← lo,← constantSum];apply sumLe;intro i mi
      have := p.loads (List.mem_range.mp (List.mem_filter.mp mi).1)
      have := (low i mi).1;unfold J;omega
    have h : 4*6 ≤ total (G.high6 x Q) J := by
      rw [← hi,← constantSum];apply sumLe;intro i mi
      have := p.loads (List.mem_range.mp (List.mem_filter.mp mi).1)
      obtain ⟨_,_,_⟩ := high i mi;unfold J;omega
    unfold J at *;omega
  have swap : G.Ten x b a := by
    have t := G.inactiveSizePair p.toPair67
    have := p.six
    have := G.blockOdd p.flat x a p.ha
    exact ⟨⟨p.degree,p.small,p.hb,p.ha,p.actB,p.actA,p.ne.symm,G.swapCover p.cover⟩,
      p.flat,p.conn,p.odd,p.six,by omega⟩
  obtain ⟨D,E,F,T,s⟩ := swap.ordered
  obtain ⟨_,_,low',high',_⟩ := swap.finalCase s
  have same (i) (h : i < 6) :
      G.freq6 x Q i = G.freq6 x T i ∧
      J i + G.freq6 x (G.missA x a) i + G.freq6 x (G.missA x b) i = 15 + G.freq6 x Q i := by
    have l := p.loads h
    have k := swap.loads h
    rw [G.bothSwap] at k
    have e : G.freq6 x (G.missA x b) i = G.freq6 x (G.side x b a) i + G.freq6 x Q i :=
      p.counts r (fun c => (G.adj (G.at6 x i) c).toNat)
    have f : G.freq6 x (G.missA x a) i = G.freq6 x (G.side x a b) i + G.freq6 x T i :=
      swap.counts s (fun c => (G.adj (G.at6 x i) c).toNat)
    unfold J;omega
  have l : total (G.low6 x Q) J = 2*8 := by
    rw [← lo,← constantSum];apply totalEq;intro i mi
    obtain ⟨m,n⟩ := List.mem_filter.mp mi
    obtain ⟨e,f⟩ := same i (List.mem_range.mp m)
    have mt : i ∈ G.low6 x T := List.mem_filter.mpr ⟨m,by rw [← e];exact n⟩
    obtain ⟨_,_⟩ := low i mi
    have := (low' i mt).1;omega
  have k : total (G.high6 x Q) J = 4*6 := by
    rw [← hi,← constantSum];apply totalEq;intro i mi
    obtain ⟨m,n⟩ := List.mem_filter.mp mi
    obtain ⟨e,f⟩ := same i (List.mem_range.mp m)
    have mt : i ∈ G.high6 x T := List.mem_filter.mpr ⟨m,by rw [← e];exact n⟩
    obtain ⟨_,_,_⟩ := high i mi
    have := (high' i mt).1;omega
  unfold J at *;omega
end Ten

theorem orderAtLeast69 (G : Graph α) (flat : G.Flat) (conn : G.Connected)
    (odd : G.V.length % 2 = 1) (order : 3 < G.V.length) : 69 ≤ G.V.length := by
  apply Nat.le_of_not_gt;intro bad
  have small : G.V.length ≤ 67 := by omega
  obtain ⟨x,L,d,c,shapes⟩ := G.residual67 flat conn odd order small
  rcases shapes with e|⟨A,B,perm,sizes,_⟩
  · subst L
    apply Iso16.impossible (G := G) (x := x)
    refine ⟨flat,conn,odd,small,d,?_⟩
    intro i mi;have t := c.2.1 i mi
    by_cases h : 0 < G.codeg x i
    · simp [total,h] at t
    omega
  have cover : G.Cover x (fun y => decide (0 < G.codeg x y)) [A,B] := by
    rcases perm with rfl|rfl
    · exact c
    exact G.swapCover c
  rcases sizes with ⟨sum,_⟩|⟨sum,l,_⟩
  · exact G.excludeFour67 flat conn odd small d cover sum
  obtain ⟨a,ma,act,rfl⟩ := cover.1 A (by simp)
  obtain ⟨b,mb,actb,rfl⟩ := cover.1 B (by simp)
  have ne : G.block x a ≠ G.block x b := by simpa using G.activeDistinct flat cover
  have p : G.Pair67 x a b := ⟨d,small,G.memNbr.mp ma,G.memNbr.mp mb,act,actb,ne,cover⟩
  have := G.inactiveSizePair p
  exact Ten.impossible (G := G) (x := x) (a := a) (b := b) ⟨p,flat,conn,odd,by omega,by omega⟩

#print axioms Ten.impossible
#print axioms orderAtLeast69
#check orderAtLeast69
end PC90318.Graph
