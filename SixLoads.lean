import AllowedSix
namespace PC90318.Graph
open Walsh Local12 SixMasks
open Local12.Fast
variable {α : Type} {G : Graph α} [DecidableEq α] {x a b : α} {U V W Q : List α}
set_option linter.unusedSectionVars false

def freq6 (G : Graph α) (x : α) (L : List α) (i : Nat) :=
  total L (fun c => (G.adj (G.at6 x i) c).toNat)
def low6 (G : Graph α) (x : α) (Q : List α) :=
  (List.range 6).filter (fun i => G.freq6 x Q i == 1)
def high6 (G : Graph α) (x : α) (Q : List α) :=
  (List.range 6).filter (fun i => !(G.freq6 x Q i == 1))

theorem lowMask {i} (m : i ∈ labels) : ∃ j, j < 6 ∧ i = 2^j := allLabel m

namespace Ten
variable (p : G.Ten x a b)
include p

theorem counts (r : Parts6 G x a b U V W Q) (f : α → Nat) :
    total (G.missA x b) f = total (G.side x b a) f + total Q f := by
  let g := fun c => if G.hits (G.block x b) c = 0 then f c else 0
  have z {L} (l : Group6 G x a b L false) : total L g = 0 := by
    rw [totalEq (g := fun _ => 0) (by intro i m;simp [g,l.pureCol i m]),constantSum,Nat.mul_zero]
  have e := r.split g
  rw [z r.u,z r.v,z r.w,totalEq (L := Q) (g := f) (by intro i m;simp [g,r.q.pureCol i m])] at e
  simp only [Nat.zero_add] at e
  rw [← e];unfold missA side missed
  rw [sumFiltered,sumFiltered,sumFiltered,sumFiltered,← total_add]
  apply totalEq;intro i mi
  simp only [g,decide_eq_true_eq,G.missBit p.flat p.ha (G.memExt.mp mi)]
  cases mix G.adj (G.block x a) i <;> by_cases q : G.hits (G.block x b) i = 0 <;> simp [q]

theorem loads {i} (h : i < 6) :
    G.freq6 x (G.missA x a) i + G.freq6 x (G.side x b a) i + G.freq6 x (G.both x a b) i = 15 := by
  have m := p.atMem h
  obtain ⟨n,t⟩ := List.mem_filter.mp m
  have eq := G.outerCount (G.memNbr.mp n)
  rw [← G.regular p.flat p.conn x _,p.degree] at eq
  simp at t
  let f := fun c => (G.adj (G.at6 x i) c).toNat
  have u : total (G.selected x (G.block x a)) f = total (G.side x b a) f + total (G.both x a b) f := by
    unfold side both selected missed
    rw [sumFiltered,sumFiltered,sumFiltered,sumFiltered,sumFiltered,← total_add]
    apply totalEq;intro c mc
    simp only [decide_eq_true_eq,G.missBit p.flat p.hb (G.memExt.mp mc)]
    cases mix G.adj (G.block x b) c <;> cases mix G.adj (G.block x a) c <;> simp
  rw [G.splitMiss p.flat p.ha,u] at eq
  unfold freq6 missA;unfold f at eq;omega

theorem listFreq {L : List α} {D} (e : List.Perm D (G.word6 x L)) {i} (h : i < 6) :
    (row D (2^i)).length = G.freq6 x L i := by
  have q := e.filter (fun z => (z &&& (2^i)) != 0)
  change List.Perm (row D (2^i)) (row _ (2^i)) at q
  rw [q.length_eq,p.codeRow h,word6,List.length_map,filterSum];rfl

theorem strFreq (r : Parts6 G x a b U V W Q) {i} (h : i < 6) :
    (row (G.strings6 x U V W Q) (2^i)).length = G.freq6 x (G.missA x a) i := by
  rw [p.listFreq stringsPerm h];unfold freq6;rw [r.split,totalAppend,totalAppend,totalAppend]

theorem rareMap (Q : List α) :
    G.rares6 x Q = (G.low6 x Q).map (fun i => 2^i) := by
  unfold rares6 low6;rw [show labels = (List.range 6).map (fun j => 2^j) by decide,List.filter_map]
  congr 1;apply List.filter_congr;intro i m;dsimp;rw [p.listFreq (listPerm Q) (List.mem_range.mp m)]

theorem noFirst (r : Parts6 G x a b U V W Q) {i} (h : i < 6)
    (lo : (row (G.strings6 x U V W Q) (2^i)).length ≤ 8)
    (z : (row (G.joints6 x U V W Q) (2^i)).isEmpty)
    (cl : clique (row (G.singles6 x U V W Q) (2^i))) : False := by
  have miss : G.freq6 x (G.both x a b) i = 0 := by
    unfold freq6;rw [totalEq (g := fun _ => 0) (by
      intro c mc
      cases t : G.adj (G.at6 x i) c with
      | false => rfl
      | true =>
        have k := p.codeBit h c;rw [t] at k
        have nz : G.code6 x c ≠ 0 := by intro e;simp [e,bit] at k
        have m : G.code6 x c ∈ row (G.joints6 x U V W Q) (2^i) :=
          List.mem_filter.mpr ⟨p.jointIn r mc nz,by rw [atBit,k]⟩
        simp at z;rw [z] at m;contradiction),constantSum,Nat.mul_zero]
  rw [p.strFreq r h] at lo
  have cap : G.freq6 x (G.side x b a) i ≤ (G.block x a).length := p.sideCap r h cl
  have := p.low;have := p.loads h;omega


theorem costMask (Q : List α) (c : α) :
    Fast.six (G.code6 x c &&& xorAll (G.rares6 x Q)) =
      total (G.low6 x Q) (fun i => (G.adj (G.at6 x i) c).toNat) := by
  rw [sixSum,p.rareMap]
  have e (i) : bit i (xorAll ((G.low6 x Q).map (fun i => 2^i))) = decide (i ∈ G.low6 x Q) := by
    have t := xorBit ((G.low6 x Q).map (fun i => 2^i)) i
    rw [mapTotal] at t
    simp only [bit,Nat.testBit_two_pow] at t
    have nd : (G.low6 x Q).Nodup := List.nodup_range.sublist List.filter_sublist
    rw [countOne _ nd] at t
    unfold bit
    cases z : (xorAll ((G.low6 x Q).map (fun i => 2^i))).testBit i <;>
      by_cases m : i ∈ G.low6 x Q <;> simp [z,m] at t ⊢
  unfold low6 at *
  rw [sumFiltered];apply totalEq;intro i m
  rw [show bit i (G.code6 x c &&& xorAll _) =
    (bit i (G.code6 x c) && bit i (xorAll ((List.filter (fun j => G.freq6 x Q j == 1) (List.range 6)).map (fun i => 2^i)))) from Nat.testBit_and _ _ _,
    e,p.codeBit (List.mem_range.mp m)]
  by_cases k : G.freq6 x Q i = 1 <;> simp [m,k]

theorem budget (r : Parts6 G x a b U V W Q)
    (bound : (G.joints6 x U V W Q).all fun z =>
      decide (Fast.six z ≤ 2 * Fast.six (z &&& xorAll (G.rares6 x Q)))) :
    total (G.high6 x Q) (G.freq6 x (G.both x a b)) ≤ total (G.low6 x Q) (G.freq6 x (G.both x a b)) := by
  let J := G.both x a b
  let f := fun i c => (G.adj (G.at6 x i) c).toNat
  have cost (c) (mc : c ∈ J) : total (G.high6 x Q) (fun i => f i c) ≤ total (G.low6 x Q) (fun i => f i c) := by
    have v : Fast.six (G.code6 x c) ≤ 2 * total (G.low6 x Q) (fun i => f i c) := by
      by_cases nz : G.code6 x c = 0
      · rw [nz,show Fast.six 0 = 0 by decide];omega
      have u := of_decide_eq_true (List.all_eq_true.mp bound _ (p.jointIn r mc nz))
      rw [p.costMask] at u;exact u
    have s : total (G.high6 x Q) (fun i => f i c) + total (G.low6 x Q) (fun i => f i c) = Fast.six (G.code6 x c) := by
      rw [p.codeHits,hits,← p.atMap,mapTotal,high6,low6,sumFiltered,sumFiltered,← total_add]
      apply totalEq;intro i _;unfold f;cases (G.freq6 x Q i == 1) <;> simp
    omega
  unfold freq6
  rw [swapTotal (G.high6 x Q) J f,swapTotal (G.low6 x Q) J f]
  exact sumLe _ _ _ cost

theorem finalCase (r : Parts6 G x a b U V W Q) :
    (G.low6 x Q).length = 2 ∧ (G.high6 x Q).length = 4 ∧
    (∀ i ∈ G.low6 x Q, G.freq6 x (G.missA x a) i = 4 ∧ G.freq6 x Q i = 1) ∧
    (∀ i ∈ G.high6 x Q, G.freq6 x (G.missA x a) i = 6 ∧ G.freq6 x Q i = 3 ∧
      G.freq6 x (G.side x b a) i ≤ (G.block x a).length) ∧
    total (G.high6 x Q) (G.freq6 x (G.both x a b)) ≤ total (G.low6 x Q) (G.freq6 x (G.both x a b)) := by
  have t := p.tested r
  unfold SixMasks.test at t;dsimp only at t
  rcases (Bool.or_eq_true _ _).mp t with first|last
  · obtain ⟨z,m,h⟩ := List.any_eq_true.mp first
    obtain ⟨i,l,rfl⟩ := allLabel m
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact False.elim (p.noFirst r l h.1.1 h.1.2 h.2)
  simp only [Bool.and_eq_true] at last
  obtain ⟨⟨size,stats⟩,bound⟩ := last
  have len : (G.rares6 x Q).length = 2 := eq_of_beq size
  rw [p.rareMap,List.length_map] at len
  have stat (i) (h : i < 6) :
      if G.freq6 x Q i = 1 then G.freq6 x (G.missA x a) i = 4 else
      G.freq6 x (G.missA x a) i = 6 ∧ G.freq6 x Q i = 3 ∧ G.freq6 x (G.side x b a) i ≤ (G.block x a).length := by
    have m : 2^i ∈ labels := (show ∀ j : Fin 6, 2^j.val ∈ labels by decide) ⟨i,h⟩
    have u := List.all_eq_true.mp stats _ m
    have f := p.strFreq r h
    unfold strings6 at f
    simp only [List.contains_iff,List.mem_filter,m,true_and,p.listFreq (listPerm Q) h,beq_iff_eq,
      f,Bool.and_eq_true] at u
    split <;> rename_i z <;> simp [z] at u
    · exact u
    exact ⟨u.1.1,u.1.2,p.sideCap r h (by simpa [singles6,strings6] using u.2)⟩
  refine ⟨len,?_,?_,?_,p.budget r bound⟩
  · have s := splitFilter (List.range 6) (fun _ => true) (fun i => G.freq6 x Q i == 1)
    rw [List.filter_eq_self.mpr (show ∀ i ∈ List.range 6, true = true by simp)] at s
    simp at s;unfold low6 at len;unfold high6;omega
  · intro i mi;obtain ⟨m,e⟩ := List.mem_filter.mp mi
    have u := stat i (List.mem_range.mp m)
    have z := eq_of_beq e;rw [if_pos z] at u;exact ⟨u,z⟩
  intro i mi;obtain ⟨m,e⟩ := List.mem_filter.mp mi
  have u := stat i (List.mem_range.mp m)
  simp at e;rw [if_neg e] at u;exact u
#print axioms finalCase
end Ten
end PC90318.Graph

