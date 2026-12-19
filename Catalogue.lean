import Row
namespace PC90318.Graph.Local12
open Walsh

def rename (r : Nat → Nat) (b : Nat) :=
  pack (fun i a => bit (r i) a) b rows

structure Order (r : Nat → Nat) : Prop where
  perm : (rows.map r).Perm rows
  first : r 0 = 0

variable {α : Type} {I B : List α} {M : α → α → Bool} {d : α}
  {p : Nat → α} {q r : Nat → Nat}

theorem Encoding.changeOrder {f : α → Nat} (e : Encoding I M d p f) (o : Order r) :
    Encoding I M d (p ∘ r) (rename r ∘ f) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [← List.map_map];exact (o.perm.map p).trans e.perm
  · simp [o.first,e.first]
  · intro b
    have t := packBound (fun i a => bit (r i) a) (f b) rows
    simpa [rows] using t
  · intro j mj b
    have mr := o.perm.mem_iff.mp (List.mem_map.mpr ⟨j,mj,rfl⟩)
    have dj : rows.getD j 0 = j := by
      have u : j < rows.length := by simpa [rows] using mj
      simp only [List.getD,List.getElem?_eq_getElem u,Option.getD_some]
      simp [rows]
    unfold Function.comp rename
    rw [packBit _ _ 0 rows (by simpa [rows] using mj),dj,e.read _ mr]

structure Initial (S : List Nat) : Prop where
  unique : S.Nodup
  length : S.length = 11
  allowed : ∀ b ∈ S, good b ∧ bit 0 b
  fits : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → compatible b c
  positive : 0 < cost S 0

theorem Table.initial {F : List Nat} (h : Table F) : Initial (star F) := by
  have zero : 0 ∈ rows := by decide
  refine ⟨(start h).lower,h.full zero,?_,?_,?_⟩
  · intro b mb
    obtain ⟨m,v⟩ := List.mem_filter.mp mb
    exact ⟨h.allowed _ m,v⟩
  · intro b mb c mc
    exact h.fits _ ((start h).sub mb) _ ((start h).sub mc)
  · rw [(start h).fixed];exact h.positive _ zero

def Covers (L : List (List Nat)) : Prop :=
  ∀ S, Initial S → ∃ r, Order r ∧ ∃ A ∈ L, A ⊆ S.map (rename r)

def Solves (L : List (List Nat)) : Prop :=
  ∀ A ∈ L, ∀ F, Table F → A ⊆ F → conclusion F

theorem catalogue [DecidableEq α] {L : List (List Nat)}
    (cover : Covers L) (solve : Solves L) : MarkedParity (α := α) := by
  intro I B M d h t
  obtain ⟨p,f,e⟩ := encode h t.mem
  have H := e.table h t
  obtain ⟨r,o,A,m,s⟩ := cover _ H.initial
  have g := e.changeOrder o
  rw [← g.eight B]
  apply solve _ m _ (g.table h t)
  intro x mx
  obtain ⟨b,mb,rfl⟩ := List.mem_map.mp (s mx)
  rw [← List.map_map]
  exact List.mem_map.mpr ⟨b,(start H).sub mb,rfl⟩

#print axioms catalogue


theorem join {L R : List (List Nat)} (l : Solves L) (r : Solves R) : Solves (L ++ R) := by
  intro A m;exact (List.mem_append.mp m).elim (l A) (r A)

theorem boundOfCatalogue (G : Graph α) [DecidableEq α] {L : List (List Nat)}
    (cover : Covers L) (solve : Solves L)
    (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (order : 3 < G.V.length) : 63 ≤ G.V.length :=
  boundOfMarked G (catalogue cover solve) flat conn odd order

#print axioms boundOfCatalogue



theorem initialWindow {A F : List Nat} (h : Table F) (s : A ⊆ F)
    (nd : A.Nodup) (n : hits A 0 = 11) : Window F A allMasks := by
  refine ⟨h,nd,(start h).upper,s,(start h).cover,?_⟩
  apply Nat.le_antisymm (costLe nd s 0)
  rw [← (start h).fixed]
  apply costLe (start h).lower
  intro b mb
  obtain ⟨m,v⟩ := List.mem_filter.mp mb
  exact hitExact nd s (n.trans (h.full (show 0 ∈ rows by decide)).symm) m v

theorem solvedByProof {A : List Nat} (nd : A.Nodup) (n : hits A 0 = 11)
    (pr : Window.Proof) (check : Window.verify A allMasks pr) :
    ∀ F, Table F → A ⊆ F → conclusion F := by
  intro F h s
  exact (initialWindow h s nd n).sound pr check

#print axioms solvedByProof
end PC90318.Graph.Local12
