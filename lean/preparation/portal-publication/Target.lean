import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Finset.Disjoint

def wishpool_target_prop : Prop :=
  ∃ (A K : Finset ℕ) (d e : ℕ → ℕ),
    A.Nonempty ∧ K.Nonempty ∧ Disjoint A K ∧
    (∀ x ∈ A ∪ K, 0 < x) ∧
    (∀ x ∈ A ∪ K, ∀ y ∈ A ∪ K, x ≠ y → ¬ x ∣ y ∧ ¬ y ∣ x) ∧
    (∀ a ∈ A, 0 < d a) ∧ (∀ k ∈ K, 0 < e k) ∧
    (∑ a ∈ A, (Nat.factorial a) ^ (d a)) = ∑ k ∈ K, (Nat.factorial k) ^ (e k)
