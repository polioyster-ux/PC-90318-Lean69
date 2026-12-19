import Relabel
namespace PC90318.Graph.Local12
open Orth Fast Walsh
variable {S T D₀ : List Nat} {D L : List (List Nat)} {r : Nat → Nat}

def Needed (R : List Nat) : Prop :=
  (∃ c ∈ R, pop c = 2) ∨ ∀ c ∈ R, pop c ≤ 8

def Next (D : List (List Nat)) (T : List Nat) : Prop :=
  ∀ a ∈ T, pop a = 2 → ∀ b : Nat, b < 4096 → bit 0 b → pop b % 2 = 0 →
    pop b ≠ 2 → Orth.dot b a = 1 →
    let R := T.map (reflect (b ^^^ a))
    Needed R → (∀ c ∈ R, pop c ≠ 2 → pop b ≤ pop c) → Listed D R

def Closed (D : List (List Nat)) : Prop := ∀ T ∈ D, Next D T

def Retain (D L : List (List Nat)) : Prop :=
  ∀ T ∈ D, (∀ c ∈ T, pop c ≤ 8) → (∃ c ∈ T, pop c ≠ 2) → T ∈ L

theorem Same.sizeTransfer (o : Order r) (e : Same (S.map (rename r)) T)
    (P : Nat → Prop) : (∀ c ∈ S, P (pop c)) ↔ (∀ c ∈ T, P (pop c)) := by
  constructor
  · intro h c mc
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp ((e c).mpr mc)
    rw [o.popEq];exact h b mb
  · intro h c mc
    rw [← o.popEq c];exact h _ ((e _).mp (List.mem_map.mpr ⟨c,mc,rfl⟩))

theorem Same.needed (o : Order r) (e : Same (S.map (rename r)) T) (rel : Relevant S) :
    Needed T := by
  rcases rel with ⟨c,mc,m⟩|u
  · exact .inl ⟨_,(e _).mp (List.mem_map.mpr ⟨c,mc,rfl⟩),(o.popEq c).trans (axisSize _ m)⟩
  · exact .inr ((e.sizeTransfer o (· ≤ 8)).mp u)

theorem orbitInduction (base : axes ∈ D) (closure : Closed D)
    (h : Basis S) (rel : Relevant S) : Listed D S := by
  refine basisInduction (Listed D) ?_ ?_ h rel
  · intro R g sub rev
    refine ⟨id,Order.idOrder,axes,base,?_⟩
    have eq : R.map (rename id) = R := by
      exact ((List.map_inj_left (l := R) (f := rename id) (g := id)).mpr (fun b m => Order.ident (g.bound _ m))).trans
        (by simp)
    rw [eq];exact fun _ => ⟨fun m => sub m,fun m => rev m⟩
  · intro U _ l a ma ax b lo mark even d R gr need minB _
    obtain ⟨p,o,T,t,e⟩ := l
    have eq : Same (R.map (rename p)) (T.map (reflect (rename p b ^^^ rename p a))) :=
      e.reverse o
    apply Listed.pull o eq
    have aa := (e _).mp (List.mem_map.mpr ⟨a,ma,rfl⟩)
    have bb : pop b ≠ 2 := fun z => minB.2.1 ((axisIff lo mark).mpr z)
    refine closure T t _ aa ((o.popEq a).trans (axisSize _ ax)) _
      (o.enc.bound b) ((o.mark _).trans mark) ?_ ?_ ((o.scalar _ _).trans d)
      (eq.needed o need) ?_
    · rw [o.popEq,← diag];exact even
    · rwa [o.popEq]
    · apply (eq.sizeTransfer o (fun n => n ≠ 2 → pop (rename p b) ≤ n)).mp
      intro c mc nz;rw [o.popEq]
      exact minB.2.2 _ mc (fun m => nz (axisSize c m))

theorem initialBig (h : Initial S) : ∃ c ∈ S, pop c ≠ 2 := by
  apply Classical.byContradiction;intro no
  have z : cost S 0 = total (S.filter (bit 0)) (fun _ => 0) := by
    unfold cost charge;apply totalEq;intro b mb
    have eq : pop b = 2 := Classical.byContradiction (fun n =>
      no ⟨b,(List.mem_filter.mp mb).1,n⟩)
    change pop b - 2 = 0
    rw [eq]
  rw [constantSum,Nat.mul_zero] at z
  have := h.positive;omega

theorem coverageOfClosure (base : axes ∈ D) (closure : Closed D)
    (keep : Retain D L) : Covers L := by
  intro S h
  have sizes : ∀ b ∈ S, pop b ≤ 8 := by
    intro b m;have := (h.allowed b m).1.2;simp at this;omega
  obtain ⟨p,o,T,t,e⟩ := orbitInduction base closure (fromInitial h) (.inr sizes)
  obtain ⟨b,mb,big⟩ := initialBig h
  have u := keep T t ((e.sizeTransfer o (· ≤ 8)).mp sizes)
    ⟨_,(e _).mp (List.mem_map.mpr ⟨b,mb,rfl⟩),by rwa [o.popEq]⟩
  exact ⟨p,o,T,u,fun c mc => (e c).mpr mc⟩

#print axioms coverageOfClosure



-- Intermediate bases that contain both an axis and a column of size ten.
def auxiliary : List (List Nat) := [
  [15, 23, 39, 71, 135, 263, 519, 1031, 2043, 2045, 2049],
  [15, 507, 523, 1035, 1565, 1581, 1613, 1677, 1805, 2039, 2049],
  [15, 123, 139, 267, 523, 1035, 1943, 1959, 1991, 2045, 2049],
  [15, 413, 429, 461, 525, 1037, 1655, 1671, 1799, 2043, 2049],
  [123, 413, 537, 1049, 1559, 1683, 1811, 1973, 2005, 2031, 2049],
  [15, 125, 909, 1421, 1677, 1805, 1947, 1963, 1995, 2039, 2049],
  [15, 23, 39, 71, 903, 1415, 1671, 1799, 2043, 2045, 2049],
  [23, 27, 1011, 1085, 1117, 1427, 1683, 1811, 1949, 2031, 2049],
  [15, 503, 519, 1031, 1563, 1771, 1899, 1963, 1995, 2045, 2049],
  [29, 249, 795, 1307, 1563, 1913, 1977, 2009, 2031, 2039, 2049],
  [45, 249, 869, 933, 1003, 1323, 1579, 1847, 2015, 2025, 2049],
  [29, 45, 975, 1103, 1167, 1295, 1551, 1997, 2039, 2043, 2049],
  [125, 189, 221, 249, 795, 1307, 1563, 1817, 2031, 2039, 2049],
  [125, 507, 633, 1145, 1599, 1631, 1647, 1677, 1805, 2039, 2049],
  [123, 503, 627, 1139, 1661, 1785, 1913, 1983, 2015, 2031, 2049],
  [119, 123, 243, 371, 627, 1139, 1983, 2015, 2031, 2045, 2049],
  [123, 447, 479, 495, 523, 1035, 1655, 1779, 1907, 2045, 2049],
  [123, 399, 429, 461, 619, 1131, 1565, 1689, 1817, 2039, 2049],
  [237, 365, 503, 507, 627, 1139, 1647, 1661, 1983, 2015, 2049],
  [39, 99, 955, 1467, 1723, 1851, 1963, 1971, 2015, 2045, 2049],
  [123, 125, 1017, 1529, 1785, 1913, 1983, 2015, 2031, 2039, 2049],
  [495, 507, 1003, 1515, 1599, 1631, 1695, 1823, 2039, 2045, 2049],
  [503, 509, 1013, 1525, 1791, 1919, 1983, 2015, 2031, 2043, 2049],
  [3, 2045, 3069, 3581, 3837, 3965, 4029, 4061, 4077, 4085, 4089]]

def extended := axes :: (auxiliary ++ (batch ++ remaining))

theorem auxLarge : ∀ T ∈ auxiliary, ∃ b ∈ T, 8 < fast b := by decide +kernel

theorem keepExtended : Retain extended (batch ++ remaining) := by
  intro T m small big
  rcases List.mem_cons.mp m with e|u
  · subst T;obtain ⟨b,mb,ne⟩ := big;exact False.elim (ne (axisSize _ mb))
  rcases List.mem_append.mp u with v|w
  · obtain ⟨b,mb,t⟩ := auxLarge T v
    rw [fastEq] at t
    exact False.elim (Nat.not_lt_of_ge (small b mb) t)
  exact w

theorem boundOfClosure {α : Type} (G : Graph α) [DecidableEq α]
    (closed : Closed extended)
    (flat : G.Flat) (conn : G.Connected) (odd : G.V.length % 2 = 1)
    (order : 3 < G.V.length) : 63 ≤ G.V.length :=
  boundOfCoverage G (coverageOfClosure List.mem_cons_self closed keepExtended)
    flat conn odd order

#print axioms boundOfClosure
#check boundOfClosure
end PC90318.Graph.Local12
