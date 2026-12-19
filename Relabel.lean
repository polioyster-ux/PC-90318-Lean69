import Descent
namespace PC90318.Graph.Local12
open Walsh Orth
variable {r s : Nat → Nat} {S T : List Nat}

theorem axisSize : ∀ a ∈ axes, pop a = 2 := by decide +kernel

theorem axisIff {a : Nat} (lo : a < 4096) (m : bit 0 a) :
    a ∈ axes ↔ pop a = 2 := by
  refine ⟨axisSize a,?_⟩
  intro t
  unfold pop size wt at t
  rw [splitPoint _ 0 (show rows.Nodup from List.nodup_range) (by decide)] at t
  dsimp only at t
  rw [m,Bool.toNat_true] at t
  let L := (rows.filter (· != 0)).filter (fun i => bit i a)
  have n : L.length = 1 := by unfold L;rw [filterSum];omega
  obtain ⟨i,e⟩ := List.length_eq_one_iff.mp n
  have mi : i ∈ L := by rw [e];exact List.mem_cons_self
  obtain ⟨u,v⟩ := List.mem_filter.mp mi
  obtain ⟨mr,ne⟩ := List.mem_filter.mp u
  have nz : i ≠ 0 := by simpa using ne
  have mi := unitAt mr nz
  suffices a = unit i from this.symm ▸ mi
  apply eqBits lo (axesBits _ mi).1;intro j mj
  by_cases z : j = 0
  · subst j;rw [m,(axesBits _ mi).2.1]
  have eq : bit j a = decide (i = j) := by
    apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq]
    constructor
    · intro h
      have u : j ∈ L := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨mj,by simp [z]⟩,h⟩
      rw [e,List.mem_singleton] at u;exact u.symm
    · intro h;subst j;exact v
  rw [eq,bit,unit,Nat.testBit_xor,Nat.testBit_two_pow,
    Nat.testBit_lt_two_pow (Nat.one_lt_two_pow z),Bool.false_xor]

namespace Order

theorem compose (o : Order r) (u : Order s) : Order (r ∘ s) := by
  constructor
  · rw [← List.map_map];exact (u.perm.map r).trans o.perm
  · simp [o.first,u.first]

theorem enc (o : Order r) : Encoding rows bit 0 r (rename r) := by
  refine ⟨o.perm,o.first,?_,?_⟩
  · intro b;exact packBound _ _ rows
  · intro j mj b
    have dj : rows.getD j 0 = j := by
      have u : j < rows.length := by simpa [rows] using mj
      simp only [List.getD,List.getElem?_eq_getElem u,Option.getD_some]
      simp [rows]
    unfold rename
    rw [packBit _ _ 0 rows (by simpa [rows] using mj),dj]

theorem mapRow (o : Order r) {i : Nat} (m : i ∈ rows) : r i ∈ rows := o.enc.label m

theorem compBit (o : Order r) (u : Order s) (b : Nat) :
    rename (r ∘ s) b = rename s (rename r b) := by
  have w := (o.compose u).enc
  apply eqBits (w.bound b) (u.enc.bound _);intro i mi
  rw [w.read i mi,u.enc.read i mi,o.enc.read _ (u.mapRow mi)];rfl

theorem xor (o : Order r) (a b : Nat) :
    rename r (a ^^^ b) = rename r a ^^^ rename r b := by
  have eq (j x y) : bit j (x ^^^ y) = (bit j x ^^ bit j y) := Nat.testBit_xor _ _ _
  apply eqBits (o.enc.bound _) (Nat.xor_lt_two_pow (n := 12) (o.enc.bound _) (o.enc.bound _))
  intro i mi;rw [o.enc.read i mi,eq,eq,o.enc.read i mi,o.enc.read i mi]

theorem scalar (o : Order r) (a b : Nat) : Orth.dot (rename r a) (rename r b) = Orth.dot a b :=
  congrArg (· % 2) (o.enc.meet a b)

theorem mirror (o : Order r) (v b : Nat) :
    rename r (reflect v b) = reflect (rename r v) (rename r b) := by
  unfold reflect;rw [o.scalar];split
  · exact o.xor b v
  · rfl

theorem mark (o : Order r) (a : Nat) : bit 0 (rename r a) = bit 0 a := by
  rw [o.enc.read 0 (by decide),o.first]

theorem axis (o : Order r) {a : Nat} (lo : a < 4096) (m : bit 0 a) :
    rename r a ∈ axes ↔ a ∈ axes := by
  rw [axisIff (o.enc.bound _) ((o.mark _).trans m),axisIff lo m]
  exact iff_of_eq (congrArg (· = 2) (o.enc.sizes a))

#print axioms mirror


theorem popEq (o : Order r) (a : Nat) : pop (rename r a) = pop a := o.enc.sizes a

theorem idOrder : Order id := ⟨by simp, rfl⟩

theorem ident {a : Nat} (lo : a < 4096) : rename id a = a :=
  eqBits (idOrder.enc.bound _) lo (fun j mj => idOrder.enc.read j mj _)

end Order

def Same (S T : List Nat) : Prop := ∀ b, b ∈ S ↔ b ∈ T

theorem Same.image {S T : List Nat} (e : Same S T) (f : Nat → Nat) :
    Same (S.map f) (T.map f) := by
  intro b;rw [List.mem_map,List.mem_map]
  exact exists_congr (fun x => and_congr (e x) Iff.rfl)

def Listed (D : List (List Nat)) (S : List Nat) : Prop :=
  ∃ r, Order r ∧ ∃ T ∈ D, Same (S.map (rename r)) T

theorem Listed.pull {D : List (List Nat)} (o : Order r) (e : Same (S.map (rename r)) T)
    (u : Listed D T) : Listed D S := by
  obtain ⟨s,w,U,m,d⟩ := u
  refine ⟨r ∘ s,o.compose w,U,m,?_⟩
  have eq : rename (r ∘ s) = rename s ∘ rename r := funext (o.compBit w)
  rw [eq,← List.map_map]
  exact fun b => ((e.image (rename s)) b).trans (d b)

theorem Same.reverse {a b : Nat} (o : Order r) (e : Same (S.map (rename r)) T) :
    Same ((S.map (reflect (b ^^^ a))).map (rename r))
      (T.map (reflect (rename r b ^^^ rename r a))) := by
  have eq : rename r ∘ reflect (b ^^^ a) =
      reflect (rename r b ^^^ rename r a) ∘ rename r := by
    funext c;dsimp;rw [o.mirror,o.xor]
  rw [List.map_map,eq,← List.map_map]
  exact e.image _

#print axioms Listed.pull
#print axioms Same.reverse
end PC90318.Graph.Local12
