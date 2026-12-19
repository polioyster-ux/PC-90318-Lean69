import Completion
namespace PC90318.Graph.Local12
open Walsh Fast
namespace Orth

def dot (b c : Nat) := shared b c % 2
def reflect (v b : Nat) := if dot v b = 1 then b ^^^ v else b

theorem flip (b c : Nat) : dot b c = dot c b :=
  symIP rows (fun i => bit i b) (fun i => bit i c)

theorem add (b c d : Nat) : dot (b ^^^ c) d = (dot b d + dot c d) % 2 := by
  simpa only [dot,shared,overlap,bit,ip,Nat.testBit_xor] using
    ipAdd rows (fun i => bit i b) (fun i => bit i c) (fun i => bit i d)

theorem diag (b : Nat) : dot b b = pop b % 2 := by
  simp [dot,shared,overlap,pop,size,wt]

theorem cancel (b c : Nat) : (b ^^^ c) ^^^ c = b := by
  apply Nat.eq_of_testBit_eq;intro i
  simp only [Nat.testBit_xor];cases b.testBit i <;> cases c.testBit i <;> rfl

theorem dotSmall (b c : Nat) : dot b c < 2 := Nat.mod_lt _ (by decide)

theorem unchanged {v : Nat} (even : dot v v = 0) (b : Nat) :
    dot v (reflect v b) = dot v b := by
  unfold reflect;split
  · rw [flip,add,even,flip b v];have := dotSmall v b;omega
  · rfl

theorem inverse {v : Nat} (even : dot v v = 0) (b : Nat) :
    reflect v (reflect v b) = b := by
  rw [reflect,unchanged even];unfold reflect
  split <;> simp_all only [ite_true,ite_false,cancel,not_false_eq_true]

theorem isometry {v : Nat} (even : dot v v = 0) (b c : Nat) :
    dot (reflect v b) (reflect v c) = dot b c := by
  have t : dot b (reflect v c) = (dot b c + dot v b * dot v c) % 2 := by
    have := dotSmall v c
    have := dotSmall b c
    unfold reflect;split
    · rename_i h;rw [flip,add,flip c b,h];simp
    · rename_i h;rw [show dot v c = 0 by omega];simp;omega
  have := dotSmall v b
  have := dotSmall b c
  rw [reflect];split
  · rename_i h;rw [add,unchanged even,t,h,Nat.one_mul];omega
  · rename_i h;rw [t,show dot v b = 0 by omega,Nat.zero_mul];omega

structure Basis (S : List Nat) : Prop where
  unique : S.Nodup
  length : S.length = 11
  bound : ∀ b ∈ S, b < 4096
  mark : ∀ b ∈ S, bit 0 b
  even : ∀ b ∈ S, dot b b = 0
  off : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → dot b c = 1

variable {S : List Nat}

theorem fromInitial (h : Initial S) : Basis S := by
  refine ⟨h.unique,h.length,fun b m => (h.allowed b m).1.1,fun b m => (h.allowed b m).2,?_,?_⟩
  · intro b m;rw [diag]
    have := (h.allowed b m).1.2
    simp at this;omega
  · intro b mb c mc ne
    rcases h.fits b mb c mc ne with z|o
    · have p : 0 < shared b c := (positiveBit rows (fun i => bit i b && bit i c)).mpr
        ⟨0,by decide,by simp [(h.allowed b mb).2,(h.allowed c mc).2]⟩
      omega
    · exact o

theorem Basis.move (h : Basis S) {v : Nat} (even : dot v v = 0)
    (lo : v < 4096) (z : bit 0 v = false) : Basis (S.map (reflect v)) := by
  refine ⟨?_,by rw [List.length_map,h.length],?_,?_,?_,?_⟩
  · unfold List.Nodup;rw [List.pairwise_map]
    apply List.Pairwise.imp _ h.unique
    intro b c ne eq
    have := congrArg (reflect v) eq
    rw [inverse even,inverse even] at this
    exact ne this
  · intro a m;obtain ⟨b,mb,rfl⟩ := List.mem_map.mp m
    unfold reflect;split
    · exact Nat.xor_lt_two_pow (n := 12) (h.bound b mb) lo
    · exact h.bound b mb
  · intro a m;obtain ⟨b,mb,rfl⟩ := List.mem_map.mp m
    have t := h.mark b mb
    unfold bit at *
    unfold reflect;split
    · rw [Nat.testBit_xor,z,t];rfl
    · exact t
  · intro a m;obtain ⟨b,mb,rfl⟩ := List.mem_map.mp m
    rw [isometry even,h.even b mb]
  · intro a m d u ne
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp m
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp u
    rw [isometry even];exact h.off b mb c mc (fun eq => ne (congrArg _ eq))

#print axioms Basis.move


def unit (i : Nat) := (1 : Nat) ^^^ 2^i
def axes := (rows.filter (· != 0)).map unit
theorem axesLen : axes.length = 11 := by decide
theorem axesND : axes.Nodup := by decide
theorem axesBits : ∀ a ∈ axes, a < 4096 ∧ bit 0 a ∧ dot a a = 0 := by decide +kernel
theorem axesOff : ∀ a ∈ axes, ∀ b ∈ axes, a ≠ b → dot a b = 1 := by decide +kernel

theorem unitAt {i : Nat} (mi : i ∈ rows) (nz : i ≠ 0) : unit i ∈ axes :=
  List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨mi,by simp [nz]⟩,rfl⟩

theorem unitDot {b i : Nat} (m : bit 0 b) (mi : i ∈ rows) (nz : i ≠ 0) :
    dot b (unit i) = (1 + (bit i b).toNat) % 2 := by
  unfold dot shared overlap
  have nd : rows.Nodup := List.nodup_range
  have u : i ∈ rows.filter (· != 0) := List.mem_filter.mpr ⟨mi,by simp [nz]⟩
  have bt : bit 0 (unit i) = true := by
    rw [bit,unit,Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false nz];rfl
  have bi : bit i (unit i) = true := by
    rw [bit,unit,Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_true rfl,
      Nat.testBit_lt_two_pow (Nat.one_lt_two_pow nz)];rfl
  rw [splitPoint _ 0 nd (by decide),splitPoint _ i (nd.sublist List.filter_sublist) u,m,bt,bi]
  have z : total ((rows.filter (· != 0)).filter (· != i))
      (fun j => (bit j b && bit j (unit i)).toNat) =
      total ((rows.filter (· != 0)).filter (· != i)) (fun _ => 0) := by
    apply totalEq;intro j mj
    simp only [List.mem_filter,bne_iff_ne] at mj
    unfold bit unit
    rw [Nat.testBit_xor,Nat.testBit_two_pow,
      decide_eq_false mj.2.symm,Nat.testBit_lt_two_pow (Nat.one_lt_two_pow mj.1.2)]
    simp
  rw [z,constantSum];simp


theorem unitAvoid {b i : Nat} (m : bit 0 b) (mi : i ∈ rows) (nz : i ≠ 0)
    (e : dot b (unit i) = 1) : bit i b = false := by
  rw [unitDot m mi nz] at e
  cases t : bit i b <;> simp [t] at e ⊢

theorem eqBits {a b : Nat} (lo : a < 4096) (lb : b < 4096)
    (h : ∀ i ∈ rows, bit i a = bit i b) : a = b := by
  apply Nat.eq_of_testBit_eq;intro i
  by_cases lt : i < 12
  · exact h i (List.mem_range.mpr lt)
  have ex : 4096 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < 2) (show 12 ≤ i by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lo ex),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lb ex)]




theorem Basis.pivot (h : Basis S) {b : Nat} (mb : b ∈ S) (bad : b ∉ axes) :
    ∃ a ∈ axes, a ∉ S ∧ dot b a = 1 := by
  apply Classical.byContradiction;intro no
  have rest (c) (mc : c ∈ S) (ne : b ≠ c) : c ∈ axes := by
    apply Classical.byContradiction;intro nc
    have eq : dot c b = dot c c := by
      unfold dot shared overlap;congr 1;apply totalEq;intro i mi
      cases v : bit i c with
      | false => simp
      | true =>
        have ib : bit i b := by
          by_cases z : i = 0
          · subst i;exact h.mark _ mb
          have out : unit i ∉ S := by
            intro u
            have d := h.off c mc _ u (by intro e;exact nc (e.symm ▸ unitAt mi z))
            rw [unitAvoid (h.mark _ mc) mi z d] at v;contradiction
          cases t : bit i b with
          | true => rfl
          | false =>
            exact False.elim (no ⟨_,unitAt mi z,out,by rw [unitDot (h.mark _ mb) mi z,t];rfl⟩)
        rw [ib]
    rw [h.off _ mc _ mb ne.symm,h.even _ mc] at eq;contradiction
  have missing : ∃ a ∈ axes, a ∉ S := by
    apply Classical.byContradiction;intro all
    have sub : axes ⊆ S := by
      intro c mc;exact Classical.byContradiction (fun n => all ⟨c,mc,n⟩)
    exact bad (sizeEqSubset axesND sub (axesLen.trans h.length.symm) mb)
  obtain ⟨a,ma,out⟩ := missing
  have sub : S.filter (· != b) ⊆ axes.filter (· != a) := by
    intro c mc
    obtain ⟨m,n⟩ := List.mem_filter.mp mc
    have ne : c ≠ b := by simpa using n
    exact List.mem_filter.mpr ⟨rest c m ne.symm,by
      have : c ≠ a := by intro e;subst c;contradiction
      simp [this]⟩
  have eq : (S.filter (· != b)).length = (axes.filter (· != a)).length := by
    have := removeLength _ b h.unique mb
    have := removeLength _ a axesND ma
    have := h.length;have := axesLen;omega
  have rev := sizeEqSubset (h.unique.sublist List.filter_sublist) sub eq
  have same : b = a := by
    apply eqBits (h.bound b mb) (axesBits _ ma).1;intro i mi
    by_cases z : i = 0
    · subst i;rw [h.mark _ mb,(axesBits _ ma).2.1]
    have u := unitAt mi z
    by_cases t : unit i = a
    · have nb : dot b (unit i) ≠ 1 := by rw [t];exact fun e => no ⟨a,ma,out,e⟩
      have na : dot a (unit i) = 0 := by rw [t];exact (axesBits _ ma).2.2
      rw [unitDot (h.mark _ mb) mi z] at nb
      rw [unitDot (axesBits _ ma).2.1 mi z] at na
      cases hb : bit i b <;> cases ha : bit i a <;> simp [hb,ha] at nb na ⊢
    · have m := List.mem_filter.mp (rev (List.mem_filter.mpr ⟨u,by simp [t]⟩))
      have ne : unit i ≠ b := by simpa using m.2
      rw [unitAvoid (h.mark _ mb) mi z (h.off _ mb _ m.1 ne.symm),
          unitAvoid (axesBits _ ma).2.1 mi z (axesOff _ ma _ u (Ne.symm t))]
  exact bad (same.symm ▸ ma)

#print axioms Basis.pivot

