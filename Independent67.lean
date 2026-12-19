import Signature67
namespace PC90318.Graph
open Walsh Pivots
variable {α : Type} {G : Graph α} [DecidableEq α] {x : α}
def distant (G : Graph α) (x : α) := G.V.filter (fun y => !G.adj x y && decide (y ∉ G.family x))
theorem distantMem {y : α} : y ∈ G.distant x ↔ G.adj x y = false ∧ y ∉ G.family x := by
  simp [distant,G.complete]
namespace Iso16
theorem distantOff (_p : G.Iso16 x) {y} (my : y ∈ G.distant x) (ny : y ≠ x) :
    Off (G.nbrs x) (G.adj y) := fun _ m =>
  Bool.eq_false_iff.mpr (fun f => (distantMem.mp my).2 (G.inFamily ny (G.memNbr.mp m) f))

theorem farBound (p : G.Iso16 x) : (G.distant x).length ≤ 4 := by
  obtain ⟨a,m⟩ := List.exists_mem_of_ne_nil (G.nbrs x) (List.length_pos_iff.mp (by rw [p.reg];decide))
  have ha := G.memNbr.mp m
  obtain ⟨J,l,ctrl⟩ := p.tiny ha
  let L := (G.distant x).filter (· != x)
  let f := G.clean x a
  have info (u) (mu : u ∈ L) : G.ker2 x a (f u) ∧ G.adj x u = false ∧ u ≠ x := by
    obtain ⟨t,n⟩ := List.mem_filter.mp mu
    have ne : u ≠ x := by simpa using n
    exact ⟨p.inKer ha (p.distantOff t ne),(distantMem.mp t).1,ne⟩
  have uniq {u v} (mu : u ∈ L) (mv : v ∈ L) (e : ∀ i ∈ J, f u i = f v i) : u = v := by
    have z := ctrl _ ((G.ker2 x a).add (info u mu).1 (info v mv).1)
      (by intro i mi;simp [plus,e i mi])
    have eq : f u = f v := by
      funext i;have t := z i (G.complete i);unfold plus at t
      cases h : f u i <;> cases k : f v i <;> simp [h,k] at t ⊢
    exact p.inject eq (info u mu).2.1 (info v mv).2.1 ha
  have cover : ∃ b c, ∀ i ∈ J, i = b ∨ i = c := by
    match J with
    | [] => exact ⟨x,x,by simp⟩
    | [b] => exact ⟨b,b,by simp⟩
    | [b,c] => exact ⟨b,c,by simp⟩
    | _::_::_::_ => simp at l
  obtain ⟨b,c,t⟩ := cover
  let key := fun u => (f u b,f u c)
  have nd : (L.map key).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    have ln : L.Nodup := (G.unique.sublist List.filter_sublist).sublist List.filter_sublist
    apply List.Pairwise.imp_of_mem _ ln
    intro u v mu mv ne e
    apply ne;apply uniq mu mv;intro i mi
    rcases t i mi with rfl|rfl
    · exact congrArg Prod.fst e
    exact congrArg Prod.snd e
  have nz (u) (mu : u ∈ L) : key u ≠ (false,false) := by
    intro e
    have z := ctrl _ (info u mu).1 (by
      intro i mi;rcases t i mi with rfl|rfl
      · exact congrArg Prod.fst e
      exact congrArg Prod.snd e)
    have sub : G.nbrs u ⊆ G.inside2 x u := by
      intro y my
      have uy := G.memNbr.mp my
      refine List.mem_filter.mpr ⟨?_,uy⟩
      have ny : y ≠ x := by intro q;subst y;rw [G.sym,(info u mu).2.1] at uy;contradiction
      have on := z y (G.complete y)
      simp [f,clean,plus,uy] at on
      have v := mixEval G.adj (G.correction x a u) y
      rw [on,Bool.toNat_true] at v
      obtain ⟨j,mj,h⟩ := G.hitsPos.mp (show 0 < G.hits (G.correction x a u) y by unfold hits;omega)
      exact G.inFamily ny (G.memNbr.mp (List.mem_filter.mp (List.mem_filter.mp mj).1).1) (G.rev h)
    obtain ⟨R,_,_,_,l,d⟩ := p.shape (info u mu).2.1
    have r := sizeMono _ _ (G.nbrUnique u) sub;rw [p.reg] at r;omega
  have le : L.length ≤ 3 := by
    rw [← List.length_map (f := key)]
    apply sizeMono _ [(false,true),(true,false),(true,true)] nd
    intro z mz
    obtain ⟨u,mu,e⟩ := List.mem_map.mp mz
    have h := nz u mu;rw [e] at h
    rcases z with ⟨i,j⟩;cases i <;> cases j <;> simp at h ⊢
  have mx : x ∈ G.distant x := distantMem.mpr ⟨G.loopless x,by simp [G.memFamily]⟩
  rw [removeLength (G.distant x) x (G.unique.sublist List.filter_sublist) mx]
  exact Nat.add_le_add_left le 1



theorem impossible (p : G.Iso16 x) : False := by
  have none (u) (mu : u ∈ G.distant x) : u = x := by
    apply Classical.byContradiction;intro n
    have no := (distantMem.mp mu).1
    let T := G.distant x
    have nd : T.Nodup := G.unique.sublist List.filter_sublist
    let L := (T.filter (· != u)).filter (· != x)
    have sub : G.nbrs u ⊆ G.inside2 x u ++ L := by
      intro b mb;have e := G.memNbr.mp mb
      by_cases m : b ∈ G.family x
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨m,e⟩)
      have off : G.adj x b = false := Bool.eq_false_iff.mpr (fun f =>
        Bool.noConfusion (e.symm.trans (p.distantOff mu n b (G.memNbr.mpr f))))
      have v : b ≠ u := by intro q;subst b;simp [G.loopless] at e
      have z : b ≠ x := by intro q;subst b;rw [G.sym,no] at e;contradiction
      exact List.mem_append_right _ (List.mem_filter.mpr
        ⟨List.mem_filter.mpr ⟨distantMem.mpr ⟨off,m⟩,by simp [v]⟩,by simp [z]⟩)
    have mx : x ∈ T.filter (· != u) := List.mem_filter.mpr
      ⟨distantMem.mpr ⟨G.loopless x,by simp [G.memFamily]⟩,by simp [Ne.symm n]⟩
    have l : T.length = 1 + (1 + L.length) := by
      rw [removeLength T u nd mu,removeLength _ x (nd.sublist List.filter_sublist) mx]
    have cap : T.length ≤ 4 := p.farBound
    have r := sizeMono _ _ (G.nbrUnique u) sub;rw [p.reg,List.length_append] at r
    obtain ⟨R,_,_,_,_,_⟩ := p.shape no;omega
  obtain ⟨b,mb⟩ := List.exists_mem_of_ne_nil (G.family x) (List.length_pos_iff.mp (by have := p.big;omega))
  have no := (G.memExt.mp (show b ∈ G.exterior x by rw [p.ext];exact mb)).2.1
  have eq : (G.inside2 x b).length + G.codeg x b = 16 := by
    have d := G.degTotal b
    rw [G.regular p.flat p.conn b x,p.deg,G.partitionV x] at d
    unfold inside2;rw [filterSum,← d.symm]
    congr 1
    rw [← G.hitsNbr,G.hitRow,← filterSum,← filterSum]
    apply Nat.le_antisymm
    · apply sizeMono _ _ ((G.nbrUnique x).sublist List.filter_sublist)
      intro i mi;obtain ⟨m,t⟩ := List.mem_filter.mp mi
      exact List.mem_filter.mpr ⟨G.restMem.mpr (by simp [G.memFamily,p.iso i m]),t⟩
    apply sizeMono _ _ ((G.unique.sublist List.filter_sublist).sublist List.filter_sublist)
    intro i mi;obtain ⟨m,t⟩ := List.mem_filter.mp mi
    refine List.mem_filter.mpr ⟨G.memNbr.mpr ?_,t⟩
    cases e : G.adj x i with
    | true => rfl
    | false =>
      have q := none i (distantMem.mpr ⟨e,G.restMem.mp m⟩)
      subst i;rw [G.sym,no] at t;contradiction
  have ev := p.flat.1 _ _ (G.memFamily.mp mb).1.symm
  have gap := p.gap mb
  obtain ⟨i,mi,t⟩ := gap
  have lt : G.codeg x b < 16 := by
    rw [← G.hitsNbr];unfold hits
    rw [splitPoint _ i (G.nbrUnique x) mi,t,Bool.toNat_false,Nat.zero_add,← filterSum]
    have r := removeLength _ i (G.nbrUnique x) mi;rw [p.reg] at r
    exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by omega)
  obtain ⟨y,my⟩ := List.exists_mem_of_ne_nil (G.inside2 x b) (List.length_pos_iff.mp (by omega))
  obtain ⟨R,B,h,_⟩ := p.atCell no my
  rw [h.size p] at eq
  have := h.odd p.flat;omega
#print axioms impossible
end Iso16
end PC90318.Graph
