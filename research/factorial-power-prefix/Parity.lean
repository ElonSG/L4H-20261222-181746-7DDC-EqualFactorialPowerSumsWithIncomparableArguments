import Mathlib

open scoped BigOperators
namespace FactorialPowerResearch

def valuationCount {ι : Type*} (s : Finset ι) (f : ι → ℕ) (j : ℕ) : ℕ :=
  (s.filter fun i => (f i).factorization 2 = j).card

theorem mod_twoPower_succ {x j : ℕ} (hx : 0 < x) (hj : j ≤ x.factorization 2) :
    x % (2^(j+1)) = if x.factorization 2 = j then 2^j else 0 := by
  have p : Nat.Prime 2 := Nat.prime_two
  have hd : 2^j ∣ x := (p.pow_dvd_iff_le_factorization hx.ne').mpr hj
  rcases hd with ⟨k,hk⟩
  have hcast : x % (2^(j+1)) = 2^j * (k % 2) := by
    rw [Nat.pow_succ]
    conv_lhs => rw [hk]
    exact Nat.mul_mod_mul_left _ _ _
  by_cases h : x.factorization 2 = j
  · rw [ite_eq_left h,hcast]
    have ho : k%2=1 := by
      rcases Nat.mod_two_eq_zero_or_one k with hz | ho
      · have he := Nat.dvd_of_mod_eq_zero hz
        obtain ⟨b,hb⟩ := he
        have hbad : 2^(j+1) ∣ x := ⟨b,by rw [hk,hb,Nat.pow_succ,Nat.mul_assoc]⟩
        have hn := (p.pow_dvd_iff_le_factorization hx.ne').mp hbad
        omega
      · exact ho
    simp [ho]
  · rw [ite_eq_right h]
    exact Nat.mod_eq_zero_of_dvd
      ((p.pow_dvd_iff_le_factorization hx.ne').mpr (by omega))

theorem valuation_count_parity {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : ι → ℕ) (g : κ → ℕ) (j : ℕ)
    (hf : ∀ i ∈ s, 0 < f i ∧ j ≤ (f i).factorization 2)
    (hg : ∀ i ∈ t, 0 < g i ∧ j ≤ (g i).factorization 2)
    (hsum : (∑ i ∈ s, f i) = ∑ i ∈ t, g i) :
    valuationCount s f j % 2 = valuationCount t g j % 2 := by
  let n := 2^(j+1)
  have hn : 2^j < n := by
    dsimp [n]
    rw [Nat.pow_succ]
    have hp : 0 < 2^j := by positivity
    omega
  have mod_term (x : ℕ) (hx : 0 < x) (hj : j ≤ x.factorization 2) :
      x ≡ (if x.factorization 2 = j then 2^j else 0) [MOD n] := by
    unfold Nat.ModEq
    rw [mod_twoPower_succ hx hj]
    split
    · rw [Nat.mod_eq_of_lt hn]
    · simp
  have hS := Nat.ModEq.sum (s := s) (fun i hi => mod_term (f i) (hf i hi).1 (hf i hi).2)
  have hT := Nat.ModEq.sum (s := t) (fun i hi => mod_term (g i) (hg i hi).1 (hg i hi).2)
  rw [hsum] at hS
  have h := hS.symm.trans hT
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h
  change valuationCount s f j * 2^j ≡ valuationCount t g j * 2^j [MOD n] at h
  rw [show n = 2^j * 2 from Nat.pow_succ 2 j,
    mul_comm (valuationCount s f j), mul_comm (valuationCount t g j)] at h
  exact Nat.ModEq.mul_left_cancel' (by positivity) h

theorem minimum_count_is_even {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f : ι → ℕ) (g : κ → ℕ) (j : ℕ)
    (hf : ∀ i ∈ s, 0 < f i ∧ j ≤ (f i).factorization 2)
    (hg : ∀ i ∈ t, 0 < g i ∧ j ≤ (g i).factorization 2)
    (hsum : (∑ i ∈ s, f i) = ∑ i ∈ t, g i) :
    Even (valuationCount s f j + valuationCount t g j) := by
  have h := valuation_count_parity s t f g j hf hg hsum
  rw [Nat.even_iff, Nat.add_mod, h]
  omega

end FactorialPowerResearch

#print axioms FactorialPowerResearch.valuation_count_parity
#print axioms FactorialPowerResearch.minimum_count_is_even
