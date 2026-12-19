import Remaining

namespace PC90318.Graph.Local12
open Walsh Fast

def candidates (A : List Nat) := A ++ (((List.range 2048).filter fun k =>
  [2,4,6,8].contains (fast (2*k)) && A.all (compat (2*k))).map (fun k => 2*k))

def Ready (A P : List Nat) : Prop :=
  A.Nodup ∧ hits A 0 = 11 ∧ P.Nodup ∧ (candidates A == P) = true

variable {F A P : List Nat}

theorem Ready.window (r : Ready A P) (h : Table F) (s : A ⊆ F) : Window F A P := by
  refine ⟨h,r.1,r.2.2.1,s,?_,(initialWindow h s r.1 r.2.1).fixed⟩
  rw [← eq_of_beq r.2.2.2]
  intro b m
  apply List.mem_append.mpr
  by_cases t : b ∈ A
  · exact .inl t
  have z : bit 0 b = false := Bool.eq_false_iff.mpr (fun v =>
    t (hitExact r.1 s (r.2.1.trans (h.full (show 0 ∈ rows by decide)).symm) m v))
  obtain ⟨lo,sz⟩ := h.allowed b m
  have eq : 2*(b/2) = b := by
    rw [bit,Nat.testBit_zero,decide_eq_false_iff_not] at z
    omega
  right;apply List.mem_map.mpr
  refine ⟨b/2,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,eq⟩
  dsimp only;rw [eq,fastEq]
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨List.contains_iff_mem.mpr sz,List.all_eq_true.mpr ?_⟩
  intro a ma;rw [compatEq]
  exact (fitsEq _ _).mpr (h.fits b m a (s ma) (by intro e;subst a;contradiction))

def Solved (A : List Nat) := ∀ F, Table F → A ⊆ F → conclusion F

theorem Ready.zero (r : Ready A P) (i : Nat) (mi : i ∈ rows) (z : cost P i = 0) :
    Solved A := by
  intro F h s
  have u := costLe h.unique (r.window h s).cover i
  have := h.positive i mi
  omega

theorem Ready.tree (r : Ready A P) (pr : Window.Proof) (t : Window.verify A P pr) :
    Solved A := by
  intro F h s
  exact (r.window h s).sound pr t

#print axioms Ready.window
end PC90318.Graph.Local12
