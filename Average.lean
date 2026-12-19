import Width

namespace PC90318.Graph
open Walsh
variable {α : Type} (G : Graph α) [DecidableEq α]

theorem cutAt (flat : G.Flat) {x b : α} (eb : G.ext x b) :
    ∃ R, G.OddCut x R ∧ mix G.adj R b = true := by
  have p := eb.2.2
  rw [← G.hitsNbr] at p
  obtain ⟨y,my,yb⟩ := G.hitsPos.mp p
  have hy := G.memNbr.mp my
  refine ⟨_,G.blockCut flat hy,?_⟩
  have m := G.selfLink flat x y hy
  have e := G.oddHit flat hy eb (G.hitsPos.mpr ⟨y,m,yb⟩)
  have h := mixEval G.adj (G.block x y) b
  unfold hits at e
  rw [e] at h;simpa using h

omit [DecidableEq α] in
theorem singleCut {x i : α} (m : i ∈ G.inactive x) : G.OddCut x [i] :=
  ⟨(G.singletonGood m).inside,rfl,(G.singletonGood m).vanishes⟩

theorem inactiveWitness (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x : α} {S T : List α} (pos : 0 < G.deg x)
    (cov : G.Cover x (fun y => decide (0 < G.codeg x y)) [S,T]) :
    ∃ i ∈ G.inactive x, i ∉ S ∧ i ∉ T := by
  have p := G.fourBlocks flat conn odd pos cov
  have e := splitFilter (G.nbrs x) (fun _ => true) (fun i => decide (0 < G.codeg x i))
  rw [List.filter_eq_self.mpr (show ∀ i ∈ G.nbrs x, true = true by simp)] at e
  simp at e
  simp only [List.length_cons,List.length_nil,cov.2.2,deg] at p
  have nz : 0 < (G.inactive x).length := by unfold inactive;omega
  obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp nz)
  obtain ⟨mi,ni⟩ := List.mem_filter.mp m
  have h := cov.2.1 i mi
  simp at ni
  refine ⟨i,m,?_⟩
  simp [total,ni] at h
  exact h

theorem noActiveHit (flat : G.Flat) {x b : α} {S T : List α}
    (cov : G.Cover x (fun y => decide (0 < G.codeg x y)) [S,T])
    (eb : G.ext x b) (s : mix G.adj S b = false) (t : mix G.adj T b = false) :
    ∀ i ∈ G.nbrs x, G.adj b i → i ∈ G.inactive x := by
  intro i mi bi
  refine List.mem_filter.mpr ⟨mi,?_⟩
  have h := cov.2.1 i mi
  have dis (R) (mr : R ∈ [S,T]) (f : mix G.adj R b = false) : i ∉ R := by
    intro m
    obtain ⟨a,ma,_,rfl⟩ := cov.1 R mr
    have e := G.oddHit flat (G.memNbr.mp ma) eb
      (G.hitsPos.mpr ⟨i,m,by rw [G.sym];exact bi⟩)
    unfold hits at e
    rw [← mixEval,f] at e;contradiction
  have is := dis S (by simp) s
  have it := dis T (by simp) t
  simp [total,is,it] at h
  by_cases p : 0 < G.codeg x i <;> simp [p] at h ⊢




theorem noFull (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x b : α} {S T : List α} (pos : 0 < G.deg x)
    (cov : G.Cover x (fun y => decide (0 < G.codeg x y)) [S,T]) (eb : G.ext x b) :
    ∃ R, G.OddCut x R ∧ mix G.adj R b = false := by
  have cut (R) (m : R ∈ [S,T]) : G.OddCut x R := by
    obtain ⟨a,ma,_,rfl⟩ := cov.1 R m
    exact G.blockCut flat (G.memNbr.mp ma)
  have s := cut S (by simp)
  have t := cut T (by simp)
  cases sb : mix G.adj S b with
  | false => exact ⟨S,s,sb⟩
  | true =>
    obtain ⟨i,mi,is,it⟩ := G.inactiveWitness flat conn odd pos cov
    have st : ∀ y ∈ S, y ∉ T := by
      intro y sy ty
      have h := cov.2.1 y (s.inside sy)
      cases p : decide (0 < G.codeg x y) <;> simp [total,sy,ty,p] at h
    obtain ⟨c,mc,sc,tc⟩ := G.missesTwo flat conn odd (G.singleCut mi) s t
      (by intro j m; simp; intro e; subst j; contradiction)
      (by intro j m; simp; intro e; subst j; contradiction) st
    have ec := G.memExt.mp (List.mem_filter.mp mc).1
    have cb : c ≠ b := by intro h;subst c;rw [sb] at sc;contradiction
    have h := G.overlap flat ec.1 eb.1 cb
    dsimp only at h
    have mis : ∃ j ∈ G.nbrs x, G.adj c j ∧ G.adj b j = false := by
      apply Classical.byContradiction;intro no
      have e : total (G.nbrs x) (fun z => (G.adj c z && G.adj b z).toNat) =
          G.codeg x c := by
        rw [← G.hitsNbr,G.hitRow]
        apply totalEq;intro z mz
        cases cz : G.adj c z with
        | false => simp
        | true =>
          cases bz : G.adj b z with
          | true => rfl
          | false => exact False.elim (no ⟨z,mz,cz,bz⟩)
      rw [e] at h
      have := flat.1 x c ec.1.symm
      have := ec.2.2
      omega
    obtain ⟨j,mj,cj,bj⟩ := mis
    refine ⟨_,G.singleCut (G.noActiveHit flat cov ec sc tc j mj cj),?_⟩
    rw [G.sym] at bj
    simp [mix,plus,zeroV,bj]

#print axioms noFull

omit [DecidableEq α] in
theorem mixAppend (R S : List α) (b : α) :
    mix G.adj (R ++ S) b = (mix G.adj R b ^^ mix G.adj S b) := by
  induction R with
  | nil => simp [mix,zeroV]
  | cons i R ih => simp [mix,plus,ih,Bool.xor_assoc]

omit [DecidableEq α] in
theorem mapTotal {β γ : Type} (L : List β) (f : β → γ) (g : γ → Nat) :
    total (L.map f) g = total L (fun i => g (f i)) := by
  simp [total,Function.comp_def]

omit [DecidableEq α] in
theorem balanced {x : α} (seed : List α) (hs : G.OddCut x seed) (E : List α)
    (toggle : ∀ b ∈ E, ∃ U V, G.OddCut x U ∧ G.OddCut x V ∧
      mix G.adj U b = true ∧ mix G.adj V b = false) :
    ∃ C : List (List α), 0 < C.length ∧ seed ∈ C ∧ (∀ R ∈ C, G.OddCut x R) ∧
      ∀ b ∈ E, 2 * total C (fun R => (mix G.adj R b).toNat) = C.length := by
  induction E with
  | nil => exact ⟨[seed],by simp,by simp,by simpa,by simp⟩
  | cons i E ih =>
    obtain ⟨C,pos,mc,ok,bal⟩ := ih (fun b m => toggle b (by simp [m]))
    obtain ⟨U,V,u,v,hu,hv⟩ := toggle i (by simp)
    let f := fun R => R ++ U ++ V
    refine ⟨C ++ C.map f,by simp;omega,List.mem_append.mpr (.inl mc),?_,?_⟩
    · intro R m
      rcases List.mem_append.mp m with h|h
      · exact ok R h
      obtain ⟨T,mt,rfl⟩ := List.mem_map.mp h
      exact G.mergeCuts (ok T mt) u v
    intro b mb
    rw [totalAppend,mapTotal,List.length_append,List.length_map]
    unfold f
    by_cases h : mix G.adj U b = mix G.adj V b
    · have ne : b ≠ i := by intro e; subst b; rw [hu,hv] at h; contradiction
      have p := bal b ((List.mem_cons.mp mb).resolve_left ne)
      simp only [G.mixAppend,h,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
      omega
    · rw [← total_add,totalEq (g := fun _ => 1) (by
        intro R _
        rw [G.mixAppend,G.mixAppend]
        cases a : mix G.adj U b <;> cases d : mix G.adj V b <;>
          cases mix G.adj R b <;> simp [a,d] at h ⊢),constantSum]
      omega

theorem exteriorLower (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x : α} {S T : List α} (pos : 0 < G.deg x)
    (cov : G.Cover x (fun y => decide (0 < G.codeg x y)) [S,T]) :
    2 * G.deg x ≤ (G.exterior x).length + 2 := by
  have seed : G.OddCut x S := by
    obtain ⟨a,ma,_,e⟩ := cov.1 S (by simp)
    rw [e];exact G.blockCut flat (G.memNbr.mp ma)
  obtain ⟨C,p,_,ok,bal⟩ := G.balanced S seed (G.exterior x) (by
    intro b mb
    obtain ⟨U,u,hu⟩ := G.cutAt flat (G.memExt.mp mb)
    obtain ⟨V,v,hv⟩ := G.noFull flat conn odd pos cov (G.memExt.mp mb)
    exact ⟨U,V,u,v,hu,hv⟩)
  have le : total C (fun _ => G.deg x) ≤
      total C (fun R => total (G.exterior x) (fun b => (mix G.adj R b).toNat) + 1) := by
    apply sumLe;intro R m
    rw [← filterSum]
    exact (G.width flat conn odd (ok R m)).1
  rw [constantSum,total_add,constantSum,Nat.mul_one,swapTotal C (G.exterior x)
    (fun R b => (mix G.adj R b).toNat)] at le
  have eq := totalEq (L := G.exterior x) (g := fun _ => C.length)
    (f := fun b => 2 * total C (fun R => (mix G.adj R b).toNat)) bal
  rw [timesSum,constantSum] at eq
  apply Nat.le_of_mul_le_mul_left _ p
  rw [Nat.mul_add,Nat.mul_comm C.length (G.exterior x).length,Nat.mul_left_comm C.length 2]
  omega

#print axioms exteriorLower

end PC90318.Graph

