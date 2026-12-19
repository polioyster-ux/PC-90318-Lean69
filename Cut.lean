import Projection

namespace PC90318.Graph
open Walsh
variable {α : Type} (G : Graph α) [DecidableEq α]

def BalancedAt (x : α) (C : List (List α)) :=
  ∀ b ∈ G.exterior x, 2 * total C (fun R => (mix G.adj R b).toNat) = C.length

theorem translate {x : α} {C : List (List α)} (bal : G.BalancedAt x C)
    (U V : List α) : G.BalancedAt x (C.map (fun R => R ++ U ++ V)) := by
  intro b mb
  have p := bal b mb
  rw [mapTotal,List.length_map]
  by_cases h : mix G.adj U b = mix G.adj V b
  · simp only [G.mixAppend,h,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
    exact p
  have e : total C (fun R => (mix G.adj R b).toNat) +
      total C (fun R => (mix G.adj (R ++ U ++ V) b).toNat) = C.length := by
    rw [← total_add,totalEq (g := fun _ => 1) (by
      intro R _
      rw [G.mixAppend,G.mixAppend]
      cases a : mix G.adj U b <;> cases d : mix G.adj V b <;>
        cases mix G.adj R b <;> simp [a,d] at h ⊢),constantSum,Nat.mul_one]
  omega

def cost (x : α) (R : List α) := (G.selected x R).length + 1

theorem price {x : α} {C : List (List α)} (bal : G.BalancedAt x C)
    (small : (G.exterior x).length ≤ 2 * G.deg x) :
    total C (G.cost x) ≤ C.length * (G.deg x + 1) := by
  have e : total C (G.cost x) =
      total C (fun R => total (G.exterior x) (fun b => (mix G.adj R b).toNat) + 1) := by
    apply totalEq;intro i _
    rw [← filterSum];rfl
  rw [e,total_add,constantSum,Nat.mul_one,swapTotal C (G.exterior x)
    (fun R b => (mix G.adj R b).toNat)]
  have eq := totalEq (L := G.exterior x) (g := fun _ => C.length)
    (f := fun b => 2 * total C (fun R => (mix G.adj R b).toNat)) bal
  rw [timesSum,constantSum] at eq
  have h := Nat.mul_le_mul_right C.length small
  rw [Nat.mul_assoc,Nat.mul_comm (G.deg x)] at h
  rw [Nat.mul_add,Nat.mul_one];omega

omit [DecidableEq α] in
theorem strictSum {β : Type} (L : List β) (f : β → Nat) (k : Nat)
    (le : ∀ i ∈ L, k ≤ f i) (lt : ∃ i ∈ L, k < f i) :
    L.length * k < total L f := by
  induction L with
  | nil => simp at lt
  | cons i L ih =>
    have h := le i (by simp)
    have t : ∀ j ∈ L, k ≤ f j := fun j m => le j (by simp [m])
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    change _ < f i + total L f
    obtain ⟨j,m,p⟩ := lt
    rcases List.mem_cons.mp m with rfl|mj
    · have l := sumLe L (fun _ => k) f t
      rw [constantSum] at l;omega
    have := ih t ⟨j,mj,p⟩
    omega


theorem cutConflict (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x a b d : α} {S T U V : List α} (ha : G.adj x a)
    (s : G.OddCut x S) (t : G.OddCut x T) (u : G.OddCut x U) (v : G.OddCut x V)
    (mb : b ∈ G.selected x S) (md : d ∈ G.selected x S) (ne : d ≠ b)
    (dis : G.proj x b d = false) (ub : mix G.adj U b = false)
    (tb : mix G.adj T b = false) (ud : mix G.adj U d) (vd : mix G.adj V d = false)
    (wide : G.deg x + 3 ≤ (G.selected x T).length)
    (small : (G.exterior x).length ≤ 2 * G.deg x)
    (toggle : ∀ i ∈ G.exterior x, ∃ A B, G.OddCut x A ∧ G.OddCut x B ∧
      mix G.adj A i = true ∧ mix G.adj B i = false) : False := by
  obtain ⟨C,_,mc,ok,bal⟩ := G.balanced T t (G.exterior x) toggle
  obtain ⟨eb,sb⟩ := List.mem_filter.mp mb
  obtain ⟨ed,sd⟩ := List.mem_filter.mp md
  let F := fun R => R ++ S ++ U
  let H := fun R => R ++ S ++ V
  let P := fun R => G.cost x R + G.cost x (F R)
  have pair (R) (r : G.OddCut x R) :
      2 * G.deg x + 4 * (mix G.adj R d).toNat + (decide (R = T)).toNat ≤ P R := by
    have fr : G.OddCut x (F R) := G.mergeCuts r s u
    have lo := (G.width flat conn odd r).1
    have hi := (G.width flat conn odd fr).1
    unfold P cost
    have extra : G.deg x + (decide (R = T)).toNat ≤ (G.selected x R).length + 1 := by
      by_cases eq : R = T
      · subst R;simp;omega
      simp [eq];omega
    cases rd : mix G.adj R d with
    | false => simp only [Bool.toNat_false];omega
    | true =>
      simp only [Bool.toNat_true]
      cases rb : mix G.adj R b with
      | true =>
        have nt : R ≠ T := by intro e;subst R;rw [tb] at rb;contradiction
        have h := G.widePair flat conn odd r ha (List.mem_filter.mpr ⟨eb,rb⟩)
          (List.mem_filter.mpr ⟨ed,rd⟩) ne dis
        simp [nt];omega
      | false =>
        have fb : mix G.adj (F R) b := by simp [F,G.mixAppend,sb,ub,rb]
        have fd : mix G.adj (F R) d := by simp [F,G.mixAppend,sd,ud,rd]
        have h := G.widePair flat conn odd fr ha (List.mem_filter.mpr ⟨eb,fb⟩)
          (List.mem_filter.mpr ⟨ed,fd⟩) ne dis
        omega
  have four (R) (r : G.OddCut x R) :
      4 * (G.deg x + 1) + (decide (R = T)).toNat ≤ P R + P (H R) := by
    have l := pair R r
    have h := pair (H R) (G.mergeCuts r s v)
    have e : mix G.adj (H R) d = !mix G.adj R d := by simp [H,G.mixAppend,sd,vd]
    rw [e] at h
    cases e : mix G.adj R d <;> simp [e] at l h <;> omega
  have lower := strictSum C (fun R => P R + P (H R)) (4 * (G.deg x + 1))
    (fun R m => by dsimp only;have := four R (ok R m);omega)
    ⟨T,mc,by dsimp only;have := four T t;simp at this;omega⟩
  have upper (D : List (List α)) (h : G.BalancedAt x D) :
      total D P ≤ 2 * (D.length * (G.deg x + 1)) := by
    have e := G.price (G.translate h S U) small
    rw [mapTotal,List.length_map] at e
    unfold P F
    rw [total_add]
    have := G.price h small
    omega
  have t1 := upper C bal
  have t2 := upper (C.map H) (G.translate bal S V)
  rw [mapTotal,List.length_map] at t2
  rw [total_add,Nat.mul_left_comm C.length 4] at lower
  omega

#print axioms cutConflict


theorem twoBlockDistance (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    {x : α} {S T : List α} (pos : 0 < G.deg x)
    (cov : G.Cover x (fun y => decide (0 < G.codeg x y)) [S,T]) :
    2 * G.deg x < (G.exterior x).length := by
  apply Nat.lt_of_not_ge
  intro small
  obtain ⟨i,mi,is,it⟩ := G.inactiveWitness flat conn odd pos cov
  obtain ⟨a,ma,act,rfl⟩ := cov.1 S (by simp)
  obtain ⟨c,mc,actc,rfl⟩ := cov.1 T (by simp)
  have ha := G.memNbr.mp ma
  have hc := G.memNbr.mp mc
  have s := G.blockCut flat ha
  have t := G.blockCut flat hc
  have u := G.singleCut mi
  have st : ∀ y ∈ G.block x a, y ∉ G.block x c := by
    intro y sy ty
    have h := cov.2.1 y (s.inside sy)
    cases p : decide (0 < G.codeg x y) <;> simp [total,sy,ty,p] at h
  have ts : ∀ y ∈ G.block x c, y ∉ G.block x a := fun y m n => st y n m
  have us : ∀ y ∈ [i], y ∉ G.block x a := by simpa
  have ut : ∀ y ∈ [i], y ∉ G.block x c := by simpa
  obtain ⟨b,d,mb,md,ne,dis,ub,tb,ud⟩ := G.blockPair flat conn odd ha act u t us ts ut
  obtain ⟨e,f,me,mf,nf,ef,_⟩ := G.blockPair flat conn odd hc actc u s ut st us
  have wide := G.widePair flat conn odd t hc me mf nf ef
  obtain ⟨V,v,vd⟩ := G.noFull flat conn odd pos cov
    (G.memExt.mp (List.mem_filter.mp md).1)
  apply G.cutConflict flat conn odd ha s t u v mb md ne dis ub tb ud vd wide small
  intro j mj
  obtain ⟨A,hA,hj⟩ := G.cutAt flat (G.memExt.mp mj)
  obtain ⟨B,hB,kj⟩ := G.noFull flat conn odd pos cov (G.memExt.mp mj)
  exact ⟨A,B,hA,hB,hj,kj⟩

theorem cutHigh (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1) :
    G.CutHigh := by
  intro x L cover deg small _ len
  match L with
  | [] | [_] | _ :: _ :: _ :: _ => simp at len
  | [S,T] =>
    have := G.twoBlockDistance flat conn odd (by omega) cover
    omega

theorem degreeTwenty63 (flat : G.Flat) (conn : G.Connected)
    (odd : G.V.length % 2 = 1) (base : α)
    (degree : 20 ≤ G.deg base) : 63 ≤ G.V.length := by
  by_cases small : G.V.length ≤ 61
  · obtain ⟨x,L,c,q,r,d,lo⟩ := G.highProfile flat conn odd small base degree
    exact False.elim (G.cutHigh flat conn odd x L c r d lo q)
  · omega

theorem reductionCut (flat : G.Flat) (conn : G.Connected)
    (odd : G.V.length % 2 = 1) (base : α)
    (degree : 16 ≤ G.deg base)
    (data : ∀ x L, G.Cover x (fun y => decide (0 < G.codeg x y)) L →
       G.deg x = 16 → G.V.length ≤ 61 → L.length % 2 = 0 → 2 ≤ L.length →
       ∀ R ∈ L, (∀ T ∈ L, R.length ≤ T.length) →
       Nonempty (AtSixteen L.flatten.length L.length R.length
          (G.exterior x).length (G.missed x R).length)) : 63 ≤ G.V.length :=
  G.reductionFive flat conn odd base degree (G.cutHigh flat conn odd) data

#print axioms twoBlockDistance
#print axioms degreeTwenty63
#print axioms reductionCut
end PC90318.Graph
