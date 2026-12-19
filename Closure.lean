import Family

namespace PC90318.Graph
open Walsh
variable {α : Type} (G : Graph α) [DecidableEq α]

def rest (x : α) := G.V.filter (fun y => !decide (y ≠ x ∧ 0 < G.codeg x y))
theorem restMem {x y : α} : y ∈ G.rest x ↔ y ∉ G.family x := by
  by_cases e : y = x <;> simp [rest,G.memFamily,G.complete,e]

theorem partitionV (x : α) (f : α → Nat) :
    total G.V f = total (G.family x) f + total (G.rest x) f := by
  rw [family,rest,sumFiltered,sumFiltered,← total_add]
  apply totalEq;intro i _
  cases decide (i ≠ x ∧ 0 < G.codeg x i) <;> simp

theorem layerCounts (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x b c : α} (h : G.Complement x b c) (pos : 0 < G.deg x) :
    (G.family x).length + 2 = 2 * G.deg x ∧
    ∀ w ∈ G.layer b c, wt (G.rest x) (G.adj w) = 1 := by
  let L := G.layer b c
  let r := G.deg x
  let F := G.family x
  let f := fun w => wt (G.rest x) (G.adj w)
  have size : L.length = 2 * r := G.layerSize flat conn x b c
  have split (w) : wt F (G.adj w) + f w = r := by
    unfold F f wt r;rw [← G.partitionV,← G.degTotal,G.regular flat conn w x]
  have low (w) (m : w ∈ L) : 1 ≤ f w := by
    have := split w
    have p : wt F (G.adj w) % 2 = 1 := G.layerParity flat conn odd h m
    have q : r % 4 = 0 := G.degreeFour flat conn odd x
    omega
  have column (y) (my : y ∈ F) : total L (fun w => (G.adj w y).toNat) = r := by
    have nd := G.layerND flat h
    have e : L.filter (fun w => G.adj w y) ⊆ G.nbrs y := by
      intro i m;exact G.memNbr.mpr (G.rev (List.mem_filter.mp m).2)
    have t : G.nbrs y ⊆ L.filter (fun w => G.adj w y) := by
      intro i m
      have iy := G.rev (G.memNbr.mp m)
      exact List.mem_filter.mpr ⟨G.inLayer flat h my iy,iy⟩
    rw [← filterSum _ (fun w => G.adj w y)]
    have reg : (G.nbrs y).length = r := G.regular flat conn y x
    rw [← reg]
    exact Nat.le_antisymm (sizeMono _ _ (nd.sublist List.filter_sublist) e)
      (sizeMono _ _ (G.nbrUnique y) t)
  have sum : F.length * r + total L f = L.length * r := by
    have e : total L (fun w => wt F (G.adj w) + f w) = total L (fun _ => r) :=
      totalEq (fun w _ => split w)
    rw [total_add,constantSum] at e
    unfold wt at e
    rw [swapTotal L F (fun w y => (G.adj w y).toNat),
      totalEq (g := fun _ => r) column,constantSum] at e
    exact e
  obtain ⟨w,mw,xw⟩ := G.layerExtra flat conn h pos
  have lb : 2 * r ≤ F.length + 2 := by
    have t := G.layerDim flat conn odd h (L := [w]) (by simp)
      (by intros i mi j mj ne;simp at mi mj;subst i;subst j;contradiction) (by simp [mw,xw])
    simp only [List.length_cons,List.length_nil] at t
    unfold F r;omega
  have e := sumLe L (fun _ => 1) f low
  rw [constantSum,Nat.mul_one] at e
  have eq : F.length + 2 = 2 * r := by
    have ub : (F.length + 2) * r ≤ (2 * r) * r := by rw [Nat.add_mul,← size];omega
    exact Nat.le_antisymm (Nat.le_of_mul_le_mul_right ub pos) lb
  refine ⟨eq,?_⟩
  intro i mi
  have m := low i mi
  change f i = 1
  by_cases z : 1 < f i
  · have t := strictSum L f 1 low ⟨i,mi,z⟩
    have u : (F.length + 2) * r = L.length * r := by rw [eq,size]
    rw [Nat.add_mul] at u;omega
  omega

#print axioms layerCounts


theorem lastNeighbor (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x b c : α} (h : G.Complement x b c) (pos : 0 < G.deg x)
    {w : α} (mw : w ∈ G.layer b c) :
    ∃ z ∈ G.rest x, G.adj w z ∧ ∀ t ∈ G.rest x, G.adj w t → t = z := by
  have t := (G.layerCounts flat conn odd h pos).2 w mw
  unfold wt at t
  rw [← filterSum] at t
  obtain ⟨z,e⟩ := List.length_eq_one_iff.mp t
  have m : z ∈ (G.rest x).filter (G.adj w) := by simp [e]
  obtain ⟨mz,wz⟩ := List.mem_filter.mp m
  refine ⟨z,mz,wz,?_⟩
  intro i mi wi
  have : i ∈ (G.rest x).filter (G.adj w) := List.mem_filter.mpr ⟨mi,wi⟩
  simpa [e] using this

theorem sameLast (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x b c : α} (h : G.Complement x b c) (pos : 0 < G.deg x)
    {w v z : α} (mw : w ∈ G.layer b c) (mv : v ∈ G.layer b c)
    (xw : G.adj x w = false) (xv : G.adj x v = false)
    (mz : z ∈ G.rest x) (wz : G.adj w z) : G.adj v z := by
  cases t : G.adj v z with
  | true => rfl
  | false =>
    have ne : w ≠ v := by intro e;subst w;rw [t] at wz;contradiction
    obtain ⟨y,_,_,all⟩ := G.lastNeighbor flat conn odd h pos mw
    have eq := all z mz wz
    subst y
    have e : ip (G.family x) (G.adj w) (G.adj v) = 0 := by
      have u := flat.1 w v ne
      unfold codeg at u
      rw [G.partitionV x,totalEq (L := G.rest x) (g := fun _ => 0) (by
        intro i mi
        cases wi : G.adj w i with
        | false => simp
        | true => rw [all i mi wi,t];simp),constantSum,Nat.mul_zero,Nat.add_zero] at u
      exact u
    have big := G.layerDim flat conn odd h (L := [w,v]) (by simp [ne]) (by
      intro i mi j mj ij
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mi mj
      rcases mi with rfl|rfl <;> rcases mj with m|m <;> subst j <;> try contradiction
      · exact e
      · rw [symIP];exact e) (by
      intro i mi;simp at mi;rcases mi with rfl|rfl
      · exact ⟨mw,xw⟩
      · exact ⟨mv,xv⟩)
    have := (G.layerCounts flat conn odd h pos).1
    simp at big;omega

theorem sizeEqSubset {A B : List α} (na : A.Nodup) (sub : A ⊆ B)
    (eq : A.length = B.length) : B ⊆ A := by
  intro i mi
  by_cases m : i ∈ A
  · exact m
  have t := sizeMono (i::A) B (List.nodup_cons.mpr ⟨m,na⟩) (by
    intro j h
    rcases List.mem_cons.mp h with rfl|n
    · exact mi
    exact sub n)
  simp at t;omega

theorem layerLast (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x b c : α} (h : G.Complement x b c) (pos : 0 < G.deg x) :
    ∃ z ∈ G.rest x, z ≠ x ∧ ∀ i, i ∈ G.layer b c ↔ G.adj x i ∨ G.adj z i := by
  obtain ⟨w,mw,xw⟩ := G.layerExtra flat conn h pos
  obtain ⟨z,mz,wz,_⟩ := G.lastNeighbor flat conn odd h pos mw
  have zx : z ≠ x := by intro e;subst z;rw [G.rev wz] at xw;contradiction
  have sub : G.layer b c ⊆ G.nbrs x ++ G.nbrs z := by
    intro i mi
    simp only [List.mem_append,G.memNbr]
    cases t : G.adj x i with
    | true => exact .inl rfl
    | false => exact .inr (G.rev (G.sameLast flat conn odd h pos mw mi xw t mz wz))
  have sz : (G.layer b c).length = (G.nbrs x ++ G.nbrs z).length := by
    rw [G.layerSize flat conn x,List.length_append]
    change _ = G.deg x + G.deg z
    rw [G.regular flat conn z x];omega
  have s := sizeEqSubset (G.layerND flat h) sub sz
  refine ⟨z,mz,zx,?_⟩
  intro i
  have e : i ∈ G.layer b c ↔ i ∈ G.nbrs x ++ G.nbrs z := ⟨fun m => sub m,fun m => s m⟩
  simpa [G.memNbr] using e


theorem evenCover (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {A B : List α} (na : A.Nodup) (nb : B.Nodup) (size : A.length = B.length)
    (even : B.length % 2 = 0) {x : α} (mx : x ∈ B)
    (step : ∀ i j, G.adj i j → (i ∈ A ↔ j ∈ B)) : False := by
  let f := fun y => (decide (y ∈ A)).toNat + (decide (y ∈ B)).toNat
  have eq (y) : f y = f x := by
    induction conn x y with
    | refl => rfl
    | @step i j _ ij ih =>
      rw [← ih]
      unfold f
      simp only [← step i j ij,step j i (G.rev ij),Nat.add_comm]
  have count (L : List α) (nd : L.Nodup) :
      total G.V (fun i => (decide (i ∈ L)).toNat) = L.length := by
    rw [totalEq (g := fun i => total L (fun j => (decide (j=i)).toNat)) (by
      intro i _;exact (countOne L nd i).symm),swapTotal G.V L (fun i j => (decide (j=i)).toNat)]
    rw [totalEq (g := fun _ => 1) (by
      intro j _
      rw [totalEq (g := fun i => (decide (i=j)).toNat) (by intro i _;simp [eq_comm]),
        countOne _ G.unique j];simp [G.complete]),constantSum,Nat.mul_one]
  have e : total G.V f = total G.V (fun _ => f x) := totalEq (fun i _ => eq i)
  unfold f at e
  rw [total_add,count A na,count B nb,constantSum] at e
  by_cases m : x ∈ A <;> simp [mx,m] at e <;> omega

theorem noComplement (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x b c : α} (h : G.Complement x b c) : False := by
  have pos : 0 < G.deg x := by
    have := (G.memFamily.mp h.left).2
    rw [← G.suppLength] at this
    exact Nat.lt_of_lt_of_le this (List.length_filter_le _ _)
  obtain ⟨z,mz,zx,cover⟩ := G.layerLast flat conn odd h pos
  let B := x :: z :: G.family x
  have mx : x ∈ G.rest x := by simp [G.restMem,G.memFamily]
  have nd : B.Nodup := by
    simp only [B,List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨zx.symm,G.restMem.mp mx⟩,G.restMem.mp mz,G.familyND x⟩
  have s : B.length = 2 * G.deg x := by
    have := (G.layerCounts flat conn odd h pos).1
    simp only [B,List.length_cons];omega
  apply G.evenCover conn odd (G.layerND flat h) nd
    ((G.layerSize flat conn x b c).trans s.symm) (by omega) (x := x) (by simp [B])
  intro i j ij
  constructor
  · intro mi
    obtain ⟨w,_,_,all⟩ := G.lastNeighbor flat conn odd h pos mi
    by_cases m : j ∈ G.family x
    · simp [B,m]
    have jw := all j (G.restMem.mpr m) ij
    rcases (cover i).mp mi with l|l
    · have := jw.trans (all x mx (G.rev l)).symm
      simp [B,this]
    have := jw.trans (all z mz (G.rev l)).symm
    simp [B,this]
  · intro m
    simp only [B,List.mem_cons] at m
    rcases m with rfl|rfl|m
    · exact (cover i).mpr (.inl (G.rev ij))
    · exact (cover i).mpr (.inr (G.rev ij))
    exact G.inLayer flat h m ij

#print axioms noComplement
end PC90318.Graph

