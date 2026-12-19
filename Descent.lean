import Reflection
namespace PC90318.Graph.Local12.Orth
open Walsh
variable {S : List Nat} {b a : Nat}

def nonaxis (x : Nat) := (decide (x ∉ axes)).toNat
def active (S : List Nat) := total S nonaxis

theorem axisZero {x : Nat} (m : x ∈ axes) : nonaxis x = 0 := by simp [nonaxis,m]
theorem axisOne {x : Nat} (m : x ∉ axes) : nonaxis x = 1 := by simp [nonaxis,m]

theorem switch (h : Basis S) (mb : b ∈ S) (_ma : a ∈ axes) (d : dot b a = 1) :
    reflect (b ^^^ a) b = a := by
  have t : dot (b ^^^ a) b = 1 := by rw [add,h.even b mb,flip a b,d]
  rw [reflect,if_pos t]
  apply Nat.eq_of_testBit_eq;intro i
  simp only [Nat.testBit_xor]
  cases b.testBit i <;> cases a.testBit i <;> rfl

theorem reduction (h : Basis S) (mb : b ∈ S) (nb : b ∉ axes)
    (ma : a ∈ axes) (out : a ∉ S) (d : dot b a = 1) :
    let T := S.map (reflect (b ^^^ a))
    Basis T ∧ a ∈ T ∧ active T < active S ∧ T.map (reflect (b ^^^ a)) = S := by
  have even : dot (b ^^^ a) (b ^^^ a) = 0 := by
    rw [add,flip b _,add,flip a (b ^^^ a),add,h.even b mb,(axesBits _ ma).2.2,flip a b,d]
  have lo : b ^^^ a < 4096 := Nat.xor_lt_two_pow (n := 12) (h.bound b mb) (axesBits _ ma).1
  have z : bit 0 (b ^^^ a) = false := by
    have u := h.mark _ mb
    have v := (axesBits _ ma).2.1
    unfold bit at *
    rw [Nat.testBit_xor,u,v];rfl
  have sw := switch h mb ma d
  refine ⟨h.move even lo z,List.mem_map.mpr ⟨b,mb,sw⟩,?_,?_⟩
  · have le (c) (mc : c ∈ S) :
        nonaxis (reflect (b ^^^ a) c) ≤ nonaxis c := by
      by_cases m : c ∈ axes
      · have bc : b ≠ c := by intro e;subst b;exact nb m
        have ac : a ≠ c := by intro e;subst a;exact out mc
        have eq : dot (b ^^^ a) c = 0 := by
          rw [add,h.off _ mb _ mc bc,axesOff _ ma _ m ac]
        rw [reflect,eq];simp
      · rw [axisOne m];unfold nonaxis;cases decide (reflect (b ^^^ a) c ∉ axes) <;> decide
    unfold active;rw [mapTotal,splitPoint _ b h.unique mb,splitPoint S b h.unique mb,
      sw,axisZero ma,axisOne nb]
    have t : total (S.filter (· != b)) (fun c => nonaxis (reflect (b ^^^ a) c)) ≤
        total (S.filter (· != b)) nonaxis := by
      apply sumLe;intro c mc;exact le c (List.mem_filter.mp mc).1
    omega
  · rw [List.map_map];simp [Function.comp_def,inverse even]

theorem axisBasis (h : Basis S) (z : active S = 0) : S ⊆ axes ∧ axes ⊆ S := by
  have sub : S ⊆ axes := by
    intro x m;apply Classical.byContradiction;intro n
    have t := totalMem S nonaxis x m
    rw [axisOne n] at t;unfold active at z;omega
  exact ⟨sub,sizeEqSubset h.unique sub (h.length.trans axesLen.symm)⟩

#print axioms reduction


def MinCol (S : List Nat) (b : Nat) : Prop :=
  b ∈ S ∧ b ∉ axes ∧ ∀ c ∈ S, c ∉ axes → pop b ≤ pop c

theorem pickMin (p : 0 < active S) : ∃ b, MinCol S b := by
  let L := S.filter (fun b => decide (b ∉ axes))
  have pos : 0 < L.length := by rw [filterSum];exact p
  have min (R : List Nat) (n : 0 < R.length) : ∃ b ∈ R, ∀ c ∈ R, pop b ≤ pop c := by
    induction R with
    | nil => simp at n
    | cons a R ih =>
      by_cases q : 0 < R.length
      · obtain ⟨b,m,t⟩ := ih q
        by_cases e : pop a ≤ pop b
        · refine ⟨a,List.mem_cons_self,?_⟩
          intro c mc;rcases List.mem_cons.mp mc with rfl|u
          · exact Nat.le_refl _
          · exact Nat.le_trans e (t _ u)
        · refine ⟨b,List.mem_cons_of_mem _ m,?_⟩
          intro c mc;rcases List.mem_cons.mp mc with rfl|u
          · exact Nat.le_of_not_ge e
          · exact t _ u
      · have z := List.length_eq_zero_iff.mp (show R.length = 0 by omega)
        subst R;simp
  obtain ⟨b,mb,le⟩ := min L pos
  obtain ⟨m,u⟩ := List.mem_filter.mp mb
  exact ⟨b,m,of_decide_eq_true u,fun c mc nc => le _ (List.mem_filter.mpr
    ⟨mc,decide_eq_true nc⟩)⟩

def Relevant (S : List Nat) : Prop := (∃ a ∈ S, a ∈ axes) ∨ ∀ b ∈ S, pop b ≤ 8

theorem basisInduction (C : List Nat → Prop)
    (base : ∀ S, Basis S → S ⊆ axes → axes ⊆ S → C S)
    (step : ∀ T, Basis T → C T → ∀ a ∈ T, a ∈ axes → ∀ b, b < 4096 → bit 0 b →
      dot b b = 0 → dot b a = 1 →
      let R := T.map (reflect (b ^^^ a))
      Basis R → Relevant R → MinCol R b → active T < active R → C R)
    (h : Basis S) (rel : Relevant S) : C S := by
  suffices ∀ n S, active S ≤ n → Basis S → Relevant S → C S from
    this _ _ (Nat.le_refl _) h rel
  intro n
  induction n with
  | zero =>
    intro T l g _
    have t := axisBasis g (by omega)
    exact base T g t.1 t.2
  | succ n ih =>
    intro R l g w
    by_cases z : active R = 0
    · have t := axisBasis g z
      exact base R g t.1 t.2
    obtain ⟨x,m⟩ := pickMin (Nat.pos_of_ne_zero z)
    obtain ⟨y,my,out,d⟩ := g.pivot m.1 m.2.1
    obtain ⟨u,i,lt,back⟩ := reduction g m.1 m.2.1 my out d
    have r := ih _ (by exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt l)) u (.inl ⟨y,i,my⟩)
    have t := step _ u r y i my x (g.bound _ m.1) (g.mark _ m.1) (g.even _ m.1) d
    dsimp only at t
    rw [back] at t
    exact t g w m lt

#print axioms basisInduction
end PC90318.Graph.Local12.Orth
