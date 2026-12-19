import SixMasks
namespace PC90318.Graph.SixMasks

theorem included {p : Nat → Nat → Bool} {P g : Masks}
    (sub : g ⊆ P) (pairs : g.Pairwise (fun i j => i < j ∧ p i j = true)) :
    g ∈ sets p g.length P := by
  induction g generalizing P with
  | nil => simp [sets]
  | cons i g ih =>
    obtain ⟨h,t⟩ := List.pairwise_cons.mp pairs
    rw [List.length_cons,sets]
    apply List.mem_flatMap.mpr
    refine ⟨i,sub (by simp),List.mem_map.mpr ⟨g,ih ?_ t,rfl⟩⟩
    intro j m
    exact List.mem_filter.mpr ⟨sub (List.mem_cons_of_mem _ m),by simp [(h j m).1,(h j m).2]⟩

structure Part (a : Masks) (isPure : Bool) (g : Masks) : Prop where
  pool : ∀ z ∈ g, z ∈ allSix ∧ odd z ≠ isPure ∧ ok a z = true
  within : g.Pairwise (fun z w => z < w ∧ (if isPure then fit else orth) z w = true)
  sum : xorAll g = 63

theorem Part.mem {a g : Masks} {p : Bool} (h : Part a p g) {n : Nat}
    (l : g.length = n) : g ∈ parts a p n := by
  subst n
  apply List.mem_filter.mpr
  refine ⟨included ?_ h.within,by simp [h.sum]⟩
  intro z m
  obtain ⟨s,t,u⟩ := h.pool z m
  exact List.mem_filter.mpr ⟨s,by simp [t,u]⟩

theorem verified {a b c q : Masks}
    (pa : Part [] false a) (pb : Part a false b) (pc : Part a false c)
    (pq : Part a true q) (two : a.length = 2)
    (lb : b.length ∈ [2,4,6]) (lc : c.length ∈ [2,4,6])
    (cap : b.length + c.length ≤ 8)
    (m : 2 + b.length + c.length + q.length ∈ [10,11])
    (bc : c.all (ok b)) (bq : q.all (ok b)) (cq : q.all (ok c))
    (h : gram (a ++ b ++ c ++ q)) : test a b c q = true := by

  have mb : b ∈ [2,4,6].flatMap (parts a false) :=
    List.mem_flatMap.mpr ⟨_,lb,pb.mem rfl⟩
  have mc : c ∈ [2,4,6].flatMap (parts a false) :=
    List.mem_flatMap.mpr ⟨_,lc,pc.mem rfl⟩
  have ha := List.all_eq_true.mp allChecks a (pa.mem two)
  unfold check at ha
  have t := List.all_eq_true.mp (List.all_eq_true.mp ha b mb) c mc
  simp only [cap,bc,decide_true,Bool.true_and,if_true] at t
  have u := List.all_eq_true.mp t _ m
  have v := List.all_eq_true.mp u q (pq.mem (by omega))
  simp only [bq,cq,h,Bool.true_and,if_true] at v
  exact v
#print axioms verified
end PC90318.Graph.SixMasks



