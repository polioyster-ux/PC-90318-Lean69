import Residual67
import MaskSound

namespace PC90318.Graph
open Walsh

-- Counts for independent summands of the simple-tensor span.
inductive Capacity : List Nat → List Nat → Prop
  | nil : Capacity [] []
  | cons {k s : Nat} {D S : List Nat} : s < 2 ^ k → Capacity D S → Capacity (k::D) (s::S)

structure TensorCounts (h : Nat) where
  dims : List Nat
  sizes : List Nat
  mass : sizes.sum = h
  minRank : ∀ k ∈ dims, 2 ≤ k
  capacity : Capacity dims sizes
  factorRank : 12 ≤ dims.sum + dims.length
  ambient : 13 + dims.sum ≤ h

theorem tensorCount (h : Nat) (t : TensorCounts h) : 22 ≤ h := by
  have aux (D S : List Nat) (lo : ∀ k ∈ D, 2 ≤ k)
      (cap : Capacity D S) :
      2 * D.length ≤ D.sum ∧ (2 * D.length = D.sum → S.sum ≤ 3 * D.length) := by
    induction cap with
    | nil => simp
    | @cons k s D S p _ ih =>
      have u := lo k (by simp)
      obtain ⟨le,eq⟩ := ih (fun i mi => lo i (by simp [mi]))
      simp only [List.length_cons,List.sum_cons]
      refine ⟨by omega,fun e => ?_⟩
      have k2 : k = 2 := by omega
      rw [k2] at p
      have := eq (by omega)
      omega
  have := t.ambient
  have := t.factorRank
  have := t.mass
  obtain ⟨le,eq⟩ := aux _ _ t.minRank t.capacity
  omega

theorem maskSmall (a hitLow hitHigh onlyHigh jointHigh jointLow : Nat)
    (size : a ≤ 3)
    (loads : hitLow = 2 * (15 - 4) ∧ hitHigh = 4 * (15 - 6))
    (cover : hitHigh = onlyHigh + jointHigh)
    (cap : onlyHigh ≤ 4 * a) (cost : jointHigh ≤ jointLow) (low : jointLow ≤ hitLow) : False := by
  omega

theorem maskEqual (jointHigh jointLow : Nat)
    (high : jointHigh = 4 * (15 + 3 - 6 - 6))
    (low : jointLow = 2 * (15 + 1 - 4 - 4)) (cost : jointHigh ≤ jointLow) : False := by
  omega

theorem lastLayer (h : Nat)
    (capacity : h ≤ 3)
    (nonempty : 0 < h) (degree : 16 ≤ h - 1 + 13) : False := by
  omega
#print axioms tensorCount


theorem recutSmallImpossible (d g e m w : Nat)
    (size : d ≤ 50) (split : d = g + e) (two : 6 ≤ g)
    (take : 39 ≤ w) (miss : 6 ≤ m) (count : w + m ≤ e) : False := by omega

theorem recutCapacity (d h : Nat) (size : d + h ≤ 50) (lower : 35 ≤ d)
    (cap : 16*d ≤ 240 + 16*h) : False := by omega

variable {α : Type} (G : Graph α) [DecidableEq α]

theorem jointCount67 (x a b : α) (small : G.V.length ≤ 67)
    (r : G.deg x = 16) (cover : 29 + (G.both x a b).length ≤ (G.exterior x).length)
    (t : TensorCounts (G.both x a b).length) : False := by
  have := G.distanceBound x
  have := tensorCount _ t
  omega

#print axioms jointCount67
#print axioms maskSmall
#print axioms maskEqual
#print axioms recutSmallImpossible
#print axioms recutCapacity
#print axioms lastLayer
end PC90318.Graph
