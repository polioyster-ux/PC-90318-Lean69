import SixGroups
namespace PC90318.Graph
open Walsh
variable {α : Type} {G : Graph α} [DecidableEq α] {x a b : α} {U V W Q : List α}
set_option linter.unusedSectionVars false

structure Parts6 (G : Graph α) (x a b : α) (U V W Q : List α) : Prop where
  u : Group6 G x a b U false
  v : Group6 G x a b V false
  w : Group6 G x a b W false
  q : Group6 G x a b Q true
  split : Split6 (G.missA x a) U V W Q
  two : U.length = 2
  lb : V.length ∈ [2,4,6]
  lc : W.length ∈ [2,4,6]
  cap : V.length + W.length ≤ 8
  len : 2 + V.length + W.length + Q.length ∈ [10,11]

theorem Group6.pos {s} (g : Group6 G x a b U s) (p : G.Ten x a b) : 0 < U.length := by
  obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil (G.inactive x) (List.length_pos_iff.mp (by rw [p.six];decide))
  have t := g.rows i m
  cases h : U with
  | nil => simp [h,total] at t
  | cons => simp
theorem Group6.ext {s} (g : Group6 G x a b U s) {c} (m : c ∈ U) :
    G.ext x c := G.memExt.mp (List.mem_filter.mp (g.sub m)).1

namespace Ten
variable (p : G.Ten x a b)
include p

theorem ordered : ∃ U V W Q, Parts6 G x a b U V W Q := by
  obtain ⟨U,V,W,Q,u,v,w,q,s⟩ := p.groups
  have t := s (fun _ => 1)
  simp [constantSum] at t
  have r := p.range;simp at r
  have := u.pos p;have := v.pos p;have := w.pos p;have := q.pos p
  have := u.even rfl;have := v.even rfl;have := w.even rfl
  by_cases a1 : U.length = 2
  · exact ⟨_,_,_,_,u,v,w,q,s,a1,by simp;omega,by simp;omega,by omega,by simp;omega⟩
  by_cases a2 : V.length = 2
  · exact ⟨_,_,_,_,v,u,w,q,fun f => by rw [s f];omega,a2,by simp;omega,by simp;omega,by omega,by simp;omega⟩
  exact ⟨_,_,_,_,w,u,v,q,fun f => by rw [s f];omega,by omega,by simp;omega,by simp;omega,by omega,by simp;omega⟩

theorem commonEq (c d : α) :
    G.common (G.block x a) c d + G.common (G.block x b) c d +
      G.common (G.inactive x) c d = G.common (G.nbrs x) c d := by
  let f := fun y => G.adj y c && G.adj y d
  unfold common block inactive
  rw [crossFilter _ _ f,crossFilter _ _ f,crossFilter _ _ f,← total_add,← total_add]
  apply totalEq;intro i mi
  have h := G.partitionBitPair p.toPair67 mi
  simp only [block,inactive,List.mem_filter,mi,true_and,decide_eq_true_eq] at h
  cases t : f i with
  | false => change _ = (f i).toNat;simp [t]
  | true => change _ = (f i).toNat;simp [t];cases u : decide (0 < G.codeg x i) <;> simp [u] at h ⊢ <;> exact h

theorem colParity {s} (g : Group6 G x a b U s) {c} (m : c ∈ U) :
    G.hits (G.inactive x) c % 2 = (!s).toNat := by
  have r := p.flat.1 _ _ (g.ext m).1.symm
  have l := G.loadSumPair p.toPair67 c
  rw [of_decide_eq_true (List.mem_filter.mp (g.sub m)).2] at l
  cases s with
  | true => rw [(g.pureCol c m).mpr rfl] at l;simp;omega
  | false =>
    have := G.oddHit p.flat p.hb (g.ext m) (Nat.pos_of_ne_zero (fun e => Bool.noConfusion ((g.pureCol c m).mp e)))
    simp;omega

theorem compare {c d} (mc : c ∈ G.missA x a) (ed : G.ext x d) (ne : c ≠ d) :
    let k := G.common (G.block x b) c d
    let l := G.common (G.inactive x) c d
    k + l = 0 ∨ (k+l) % 2 = 1 := by
  have h := p.commonEq c d
  rw [G.commonZero (of_decide_eq_true (List.mem_filter.mp mc).2),Nat.zero_add] at h
  dsimp;rw [h]
  by_cases e : G.common (G.nbrs x) c d = 0
  · exact .inl e
  have fam {z} (t : G.ext x z) : z ∈ G.family x := G.memFamily.mpr ⟨t.1,t.2.2⟩
  exact .inr (G.overlapOdd p.flat (fam (G.memExt.mp (List.mem_filter.mp mc).1)) (fam ed) ne (Nat.pos_of_ne_zero e))

theorem partition (r : Parts6 G x a b U V W Q) {u v w}
    (mu : u ∈ U) (mv : v ∈ V) (mw : w ∈ W) (y) (my : y ∈ G.block x b) :
    (G.adj y u).toNat + (G.adj y v).toNat + (G.adj y w).toNat = 1 := by
  obtain ⟨i,mi⟩ := List.exists_mem_of_ne_nil (G.inactive x) (List.length_pos_iff.mp (by rw [p.six];decide))
  have t := p.cross mi my;unfold ip at t;rw [r.split] at t
  have term {L z} (g : Group6 G x a b L false) (m : z ∈ L) :
      total L (fun c => (G.adj i c && G.adj y c).toNat) % 2 = (G.adj y z).toNat := by
    rw [totalEq (g := fun c => (G.adj i c && G.adj y z).toNat) (by intro c mc;rw [g.same c mc z m y my])]
    cases G.adj y z <;> simp [constantSum,g.rows i mi]
  rw [totalEq (L := Q) (g := fun _ => 0) (by
    intro c m;have z := (r.q.pureCol c m).mpr rfl
    have off := Bool.eq_false_iff.mpr (fun f => Nat.ne_of_gt (G.hitsPos.mpr ⟨y,my,f⟩) z)
    simp [off]),constantSum,Nat.mul_zero] at t
  have := term r.u mu;have := term r.v mv;have := term r.w mw
  have no : ¬ (G.adj y u ∧ G.adj y v) := by
    rintro ⟨yu,yv⟩
    have n : v ∉ U := by
      have l := r.split (fun c => (decide (c = v)).toNat)
      rw [countOne _ p.nd,countOne _ r.u.nd,countOne _ r.v.nd,countOne _ r.w.nd,countOne _ r.q.nd] at l
      intro m;simp [m,mv,r.v.sub mv] at l;omega
    have k (c) (mc : c ∈ U) : (G.common (G.block x b) u v + G.common (G.inactive x) c v) % 2 = 1 := by
      have q := p.commonEq c v
      rw [G.commonZero (of_decide_eq_true (List.mem_filter.mp (r.u.sub mc)).2),Nat.zero_add] at q
      have e : G.common (G.block x b) c v = G.common (G.block x b) u v := by
        apply totalEq;intro j m;rw [r.u.same c mc u mu j m]
      rw [e] at q;rw [q]
      exact G.commonParity p.flat (r.u.ext mc) (r.v.ext mv) (fun e => n (e ▸ mc))
        (List.mem_filter.mp my).1 (by rw [r.u.same c mc u mu y my];exact yu) yv
    have q := modEq (L := U) (f := fun c => G.common (G.block x b) u v + G.common (G.inactive x) c v)
      (g := fun _ => 1) k
    rw [total_add,constantSum,constantSum,r.two] at q
    unfold common at q
    rw [swapTotal U (G.inactive x) (fun c j => (G.adj j c && G.adj j v).toNat)] at q
    have z := modEq (L := G.inactive x)
      (f := fun j => total U (fun c => (G.adj j c && G.adj j v).toNat))
      (g := fun j => (G.adj j v).toNat) (by
        intro j mj;cases e : G.adj j v <;> simp [e,constantSum,r.u.rows j mj])
    have e := p.colParity r.v mv
    unfold hits at e;simp at e;omega
  cases e : G.adj y u <;> cases f : G.adj y v <;> cases g : G.adj y w <;>
    simp [e,f,g] at * <;> omega
end Ten
end PC90318.Graph

