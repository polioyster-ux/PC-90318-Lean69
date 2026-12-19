import Orbit
namespace PC90318.Graph.Local12
open Orth Fast Walsh

def frontier := extended.filter (fun T => T.any (fun a => fast a == 2))

theorem frontierSize : frontier.length = 83 := by decide +kernel

theorem closedOfFrontier (t : ∀ T ∈ frontier, Next extended T) : Closed extended := by
  intro T mt a ma pa
  have f : T ∈ frontier := List.mem_filter.mpr
    ⟨mt,List.any_eq_true.mpr ⟨a,ma,by simp [fastEq,pa]⟩⟩
  exact t _ f a ma pa

theorem orderedOfSubset {L M : List Nat} (nd : L.Nodup) (s : L ⊆ M)
    (len : L.length = M.length) : L.Perm M := by
  induction L generalizing M with
  | nil =>
    have eq := List.length_eq_zero_iff.mp len.symm
    subst M;exact List.Perm.refl _
  | cons a L ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    have m := s List.mem_cons_self
    have sub : L ⊆ M.erase a := by
      intro b mb
      apply (List.mem_erase_of_ne (show b ≠ a by intro e;subst b;exact n mb)).mpr
      exact s (List.mem_cons_of_mem _ mb)
    have l : L.length = (M.erase a).length := by
      rw [List.length_erase_of_mem m,← len];simp
    exact (List.Perm.cons _ (ih d sub l)).trans (List.perm_cons_erase m).symm

def ordered (r : Nat → Nat) := (r 0 == 0) && rows.all (rows.map r).contains

theorem orderOf {r : Nat → Nat} (ok : ordered r) : Order r := by
  simp only [ordered,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at ok
  exact ⟨(orderedOfSubset (show rows.Nodup from List.nodup_range) (fun b mb => ok.2 b mb)
    (by rw [List.length_map])).symm,ok.1⟩

def sameB (S T : List Nat) := S.all T.contains && T.all S.contains

theorem sameOf {S T : List Nat} (e : sameB S T) : Same S T := by
  simp only [sameB,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at e
  exact fun b => ⟨e.1 b,e.2 b⟩

def mirror (v b : Nat) := if Fast.both v b % 2 == 1 then b ^^^ v else b
theorem mirrorEq (v : Nat) : mirror v = reflect v := by
  funext b;simp [mirror,reflect,bothEq,Orth.dot]

def valid (T : List Nat) (a b : Nat) :=
  fast b % 2 == 0 && fast b != 2 && Fast.both b a % 2 == 1 &&
  (let R := T.map (mirror (b ^^^ a))
   (R.any (fun c => fast c == 2) || R.all (fun c => decide (fast c ≤ 8))) &&
   R.all (fun c => fast c == 2 || decide (fast b ≤ fast c)))

def checkSet (T : List Nat) (a : Nat) :=
  ((List.range 2048).map (fun n => 2*n+1)).filter (valid T a)

theorem inSet {T : List Nat} {a b : Nat} (lo : b < 4096) (m : bit 0 b)
    (even : pop b % 2 = 0) (n : pop b ≠ 2) (d : Orth.dot b a = 1)
    (rel : Needed (T.map (reflect (b ^^^ a))))
    (least : ∀ c ∈ T.map (reflect (b ^^^ a)), pop c ≠ 2 → pop b ≤ pop c) :
    b ∈ checkSet T a := by
  rw [bit,Nat.testBit_zero,decide_eq_true_eq] at m
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨b/2,List.mem_range.mpr (by omega),by omega⟩,?_⟩
  simp only [valid,fastEq,bothEq,mirrorEq,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    Bool.or_eq_true,List.any_eq_true,List.all_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨even,n⟩,d⟩,rel,fun c mc => Classical.or_iff_not_imp_left.mpr (least c mc)⟩

#print axioms frontierSize
#print axioms inSet


def decode (p i : Nat) := (p >>> (4*i)) % 16

def witness (D : List (List Nat)) (R : List Nat) (w : Nat × Nat) :=
  ordered (decode w.1) &&
  match D[w.2]? with
  | none => false
  | some T => sameB (R.map (rename (decode w.1))) T

theorem witnessed {D : List (List Nat)} {R : List Nat} {w : Nat × Nat}
    (ok : witness D R w) : Listed D R := by
  rw [witness,Bool.and_eq_true] at ok
  refine ⟨_,orderOf ok.1,?_⟩
  cases t : D[w.2]? with
  | none => rw [t] at ok;simp at ok
  | some U =>
    rw [t] at ok
    exact ⟨U,List.mem_of_getElem? t,sameOf ok.2⟩

def certify (D : List (List Nat)) (T : List Nat) (a : Nat) :
    List Nat → List (Nat × Nat) → Bool
  | [], [] => true
  | b::B, w::W => witness D (T.map (mirror (b ^^^ a))) w && certify D T a B W
  | _, _ => false

theorem certifySound {D : List (List Nat)} {T : List Nat} {a : Nat}
    {B : List Nat} {W : List (Nat × Nat)} (ok : certify D T a B W) :
    ∀ b ∈ B, Listed D (T.map (reflect (b ^^^ a))) := by
  induction B generalizing W with
  | nil => simp
  | cons c B ih =>
    cases W with
    | nil => contradiction
    | cons w W =>
      rw [certify,Bool.and_eq_true,mirrorEq] at ok
      intro b mb;rcases List.mem_cons.mp mb with rfl|u
      · exact witnessed ok.1
      · exact ih ok.2 b u

def Verified (T : List Nat) (a : Nat) := ∃ W, certify extended T a (checkSet T a) W = true

theorem nextOfVerified {T : List Nat} (h : ∀ a ∈ T, pop a = 2 → Verified T a) :
    Next extended T := by
  intro a ma pa b lo m ev ne d R rel minB
  obtain ⟨W,ok⟩ := h a ma pa
  exact certifySound ok b (inSet lo m ev ne d rel minB)

theorem boundOfFrontier {α : Type} (G : Graph α) [DecidableEq α]
    (check : ∀ T ∈ frontier, ∀ a ∈ T, pop a = 2 → Verified T a)
    (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (order : 3 < G.V.length) : 63 ≤ G.V.length :=
  boundOfClosure G (closedOfFrontier (fun _ m => nextOfVerified (check _ m)))
    flat conn odd order

#print axioms boundOfFrontier
#check boundOfFrontier
end PC90318.Graph.Local12
