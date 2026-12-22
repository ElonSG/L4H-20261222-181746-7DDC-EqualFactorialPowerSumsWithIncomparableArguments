import Necessary
import Mathlib.Data.Nat.Factorization.Basic

namespace FactorialPowerResearch

def termValuation (p x exponent : ℕ) : ℕ :=
  (x.factorial^exponent).factorization p

theorem not_unique_minimum_valuation
    {A K : Finset ℕ} {d e : ℕ → ℕ} {a p : ℕ}
    (ha : a ∈ A) (hp : p.Prime)
    (hA : ∀ x ∈ A.erase a, termValuation p a (d a) < termValuation p x (d x))
    (hK : ∀ x ∈ K, termValuation p a (d a) < termValuation p x (e x)) :
    (∑ x ∈ A, x.factorial ^ d x) ≠ ∑ x ∈ K, x.factorial ^ e x := by
  intro heq
  let m := p^(termValuation p a (d a)+1)
  have hdA : ∀ x ∈ A.erase a, m ∣ x.factorial^d x := by
    intro x hx
    exact (hp.pow_dvd_iff_le_factorization (Nat.pow_pos (Nat.factorial_pos x)).ne').2
      (hA x hx)
  have hdK : ∀ x ∈ K, m ∣ x.factorial^e x := by
    intro x hx
    exact (hp.pow_dvd_iff_le_factorization (Nat.pow_pos (Nat.factorial_pos x)).ne').2
      (hK x hx)
  have hda := isolated_dvd ha heq hdA hdK
  have hbad := (hp.pow_dvd_iff_le_factorization (Nat.pow_pos (Nat.factorial_pos a)).ne').1 hda
  change termValuation p a (d a)+1 ≤ termValuation p a (d a) at hbad
  omega

theorem exponent_is_valuation {p x e : ℕ}
    (hp : p.Prime) (hlo : p ≤ x) (hhi : x < 2*p) :
    termValuation p x e = e := by
  unfold termValuation
  have hdiv : x/p = 1 := Nat.div_eq_of_lt_le (by simpa using hlo) (by simpa using hhi)
  rw [Nat.factorization_pow, Finsupp.smul_apply, valuation_under_twice hp hhi, hdiv]
  simp

theorem exponent_minimum_obstruction {A K : Finset ℕ} {d e : ℕ → ℕ} {p a : ℕ}
    (ha : a ∈ A) (hp : p.Prime)
    (hrange : ∀ x ∈ A ∪ K, p ≤ x ∧ x < 2*p)
    (hA : ∀ x ∈ A.erase a, d a < d x)
    (hK : ∀ x ∈ K, d a < e x) :
    (∑ x ∈ A, x.factorial ^ d x) ≠ ∑ x ∈ K, x.factorial ^ e x := by
  have hav := exponent_is_valuation (e := d a) hp
    (hrange a (Finset.mem_union_left _ ha)).1
    (hrange a (Finset.mem_union_left _ ha)).2
  apply not_unique_minimum_valuation ha hp
  · intro x hx
    have hr := hrange x (Finset.mem_union_left _ (Finset.mem_erase.mp hx).2)
    rw [hav, exponent_is_valuation hp hr.1 hr.2]
    exact hA x hx
  · intro x hx
    have hr := hrange x (Finset.mem_union_right _ hx)
    rw [hav, exponent_is_valuation hp hr.1 hr.2]
    exact hK x hx

end FactorialPowerResearch

#print axioms FactorialPowerResearch.not_unique_minimum_valuation
#print axioms FactorialPowerResearch.exponent_minimum_obstruction
