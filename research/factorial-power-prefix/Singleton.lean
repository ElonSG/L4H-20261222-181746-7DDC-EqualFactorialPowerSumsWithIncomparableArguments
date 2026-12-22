import Necessary
import Mathlib.NumberTheory.Bertrand

namespace FactorialPowerResearch

theorem distinctFactorialPowers {a b d e : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b)
    (hd : 0 < d) (he : 0 < e) :
    a.factorial^d ≠ b.factorial^e := by
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact different_factorial_powers Nat.exists_prime_lt_and_le_two_mul ha hab he
  · exact Ne.symm (different_factorial_powers Nat.exists_prime_lt_and_le_two_mul hb hba hd)

theorem noTwoSingletons {A K : Finset ℕ} {d e : ℕ → ℕ}
    (hA : A.Nonempty) (hK : K.Nonempty) (hdis : Disjoint A K)
    (hpos : ∀ x ∈ A ∪ K, 0 < x)
    (hd : ∀ a ∈ A, 0 < d a) (he : ∀ k ∈ K, 0 < e k)
    (heq : (∑ a ∈ A, a.factorial ^ d a) = ∑ k ∈ K, k.factorial ^ e k) :
    3 ≤ A.card + K.card := by
  by_contra! hh
  have hca := hA.card_pos
  have hck := hK.card_pos
  have ha1 : A.card = 1 := by omega
  have hk1 : K.card = 1 := by omega
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp ha1
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hk1
  have hne : a ≠ b := by
    intro h
    subst b
    have hmem : a ∈ ({a} : Finset ℕ) := by simp
    exact Finset.disjoint_left.mp hdis hmem hmem
  exact distinctFactorialPowers
    (hpos a (by simp)) (hpos b (by simp)) hne (hd a (by simp)) (he b (by simp))
    (by simpa using heq)

end FactorialPowerResearch

#print axioms FactorialPowerResearch.distinctFactorialPowers
#print axioms FactorialPowerResearch.noTwoSingletons
