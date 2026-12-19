import Fast
namespace PC90318.Graph.Local12.Fast
open Walsh

def extra (A : List Nat) := (List.range 1024).filter (fun k =>
  let b := 4*k+2
  [2,4,6,8].contains (fast b) && A.all (compat b))

def capacity (A : List Nat) := hits A 1 + (extra A).length

theorem capacityBound {F A : List Nat} (h : Table F) (s : A ⊆ F) (nd : A.Nodup)
    (n : hits A 0 = 11) : 11 ≤ capacity A := by
  have one : 1 ∈ rows := by decide
  have zero : 0 ∈ rows := by decide
  have sub : F.filter (bit 1) ⊆ A.filter (bit 1) ++ (extra A).map (fun k => 4*k+2) := by
    intro b mb
    obtain ⟨m,v⟩ := List.mem_filter.mp mb
    apply List.mem_append.mpr
    by_cases old : b ∈ A
    · exact .inl (List.mem_filter.mpr ⟨old,v⟩)
    have z : bit 0 b = false := by
      exact Bool.eq_false_iff.mpr (fun t =>
        old (hitExact nd s (n.trans (h.full zero).symm) m t))
    obtain ⟨lo,sz⟩ := h.allowed b m
    have eq : 4*(b/4)+2 = b := by
      unfold bit at v z
      rw [Nat.testBit_succ,Nat.testBit_zero,decide_eq_true_eq] at v
      rw [Nat.testBit_zero,decide_eq_false_iff_not] at z
      omega
    right;apply List.mem_map.mpr
    refine ⟨b/4,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,eq⟩
    dsimp only;rw [eq,fastEq]
    apply (Bool.and_eq_true _ _).mpr
    refine ⟨List.contains_iff_mem.mpr sz,List.all_eq_true.mpr ?_⟩
    intro a ma;rw [compatEq]
    exact (fitsEq _ _).mpr (h.fits b m a (s ma) (by intro e;subst a;contradiction))
  have u := sizeMono _ _ (h.unique.sublist List.filter_sublist) sub
  rw [List.length_append,List.length_map] at u
  rw [← h.full one];exact u

theorem exclude {A : List Nat}
    (check : A.Nodup ∧ hits A 0 = 11 ∧ capacity A < 11)
    {F : List Nat} (h : Table F) (s : A ⊆ F) : False :=
  Nat.not_lt_of_ge (capacityBound h s check.1 check.2.1) check.2.2

#print axioms exclude
end PC90318.Graph.Local12.Fast
