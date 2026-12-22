import Prefix
import Mathlib.Data.Finset.Max

namespace FactorialPowerResearch

theorem smallest_pair_constraints {A K : Finset ℕ} {d e : ℕ → ℕ}
    (hA : A.Nonempty) (hK : K.Nonempty) (hdis : Disjoint A K)
    (hpos : ∀ x ∈ A ∪ K, 0 < x)
    (hd : ∀ a ∈ A, 0 < d a) (he : ∀ k ∈ K, 0 < e k)
    (heq : (∑ a ∈ A, a.factorial ^ d a) = ∑ k ∈ K, k.factorial ^ e k) :
    ∃ a b : ℕ, a ∈ A ∪ K ∧ b ∈ A ∪ K ∧ a < b ∧
      (∀ x ∈ A ∪ K, a ≤ x) ∧ (∀ x ∈ A ∪ K, x ≠ a → b ≤ x) ∧
      (∀ p : ℕ, p.Prime → a < p → b < p) ∧
      (a ∈ A → b.factorial ∣ a.factorial ^ d a ∧ 2 ≤ d a) ∧
      (a ∈ K → b.factorial ∣ a.factorial ^ e a ∧ 2 ≤ e a) := by
  let S := A ∪ K
  have hS : S.Nonempty := by
    obtain ⟨x,hx⟩ := hA
    exact ⟨x,Finset.mem_union_left _ hx⟩
  let a := S.min' hS
  have hamem : a ∈ S := Finset.min'_mem _ _
  have hamin : ∀ x ∈ A ∪ K, a ≤ x := fun x hx => Finset.min'_le S x hx
  have herase : (S.erase a).Nonempty := by
    rcases Finset.mem_union.mp hamem with ha | ha
    · obtain ⟨k,hk⟩ := hK
      have hka : k ≠ a := by intro heq'; subst k; exact Finset.disjoint_left.mp hdis ha hk
      exact ⟨k,Finset.mem_erase.mpr ⟨hka,Finset.mem_union_right _ hk⟩⟩
    · obtain ⟨x,hx⟩ := hA
      have hxa : x ≠ a := by intro heq'; subst x; exact Finset.disjoint_left.mp hdis hx ha
      exact ⟨x,Finset.mem_erase.mpr ⟨hxa,Finset.mem_union_left _ hx⟩⟩
  let b := (S.erase a).min' herase
  obtain ⟨hba,hbmem⟩ := Finset.mem_erase.mp (Finset.min'_mem (S.erase a) herase)
  have hlt : a < b := by
    have := hamin b hbmem
    exact lt_of_le_of_ne this (Ne.symm hba)
  have hbmin : ∀ x ∈ A ∪ K, x ≠ a → b ≤ x :=
    fun x hx hxa => Finset.min'_le (S.erase a) x (Finset.mem_erase.mpr ⟨hxa,hx⟩)
  have hswapmin : ∀ x ∈ K ∪ A, a ≤ x := by
    simpa [Finset.union_comm] using hamin
  have hswaprest : ∀ x ∈ K ∪ A, x ≠ a → b ≤ x := by
    simpa [Finset.union_comm] using hbmin
  refine ⟨a,b,hamem,hbmem,hlt,hamin,hbmin,?_,?_,?_⟩
  · intro p hp hap
    by_contra! hpb
    rcases Finset.mem_union.mp hamem with ha | ha
    · exact prime_gap_obstruction ha hdis hd he hbmin hp hap hpb heq
    · exact prime_gap_obstruction ha hdis.symm he hd hswaprest hp hap hpb heq.symm
  · intro ha
    exact ⟨next_factorial_divides ha hdis hd he hbmin heq,
      minimum_exponent ha (hpos a hamem) hdis hd he hamin heq⟩
  · intro ha
    exact ⟨next_factorial_divides ha hdis.symm he hd hswaprest heq.symm,
      minimum_exponent ha (hpos a hamem) hdis.symm he hd hswapmin heq.symm⟩

theorem no_all_prime_indices {A K : Finset ℕ} {d e : ℕ → ℕ}
    (hA : A.Nonempty) (hK : K.Nonempty) (hdis : Disjoint A K)
    (hpos : ∀ x ∈ A ∪ K, 0 < x)
    (hd : ∀ a ∈ A, 0 < d a) (he : ∀ k ∈ K, 0 < e k)
    (hall : ∀ x ∈ A ∪ K, x.Prime) :
    (∑ a ∈ A, a.factorial ^ d a) ≠ ∑ k ∈ K, k.factorial ^ e k := by
  intro heq
  obtain ⟨a,b,ha,hb,hab,hmin,hsmin,hgap,hleft,hright⟩ :=
    smallest_pair_constraints hA hK hdis hpos hd he heq
  exact (lt_irrefl b) (hgap b (hall b hb) hab)

end FactorialPowerResearch

#print axioms FactorialPowerResearch.smallest_pair_constraints
#print axioms FactorialPowerResearch.no_all_prime_indices
