import Target
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

namespace FactorialPowerResearch

theorem isolated_dvd {A K : Finset ℕ} {d e : ℕ → ℕ} {a m : ℕ}
    (ha : a ∈ A)
    (heq : (∑ x ∈ A, x.factorial ^ d x) = ∑ x ∈ K, x.factorial ^ e x)
    (hA : ∀ x ∈ A.erase a, m ∣ x.factorial ^ d x)
    (hK : ∀ x ∈ K, m ∣ x.factorial ^ e x) :
    m ∣ a.factorial ^ d a := by
  have hrest : m ∣ ∑ x ∈ A.erase a, x.factorial ^ d x := Finset.dvd_sum hA
  have htotal : m ∣ ∑ x ∈ A, x.factorial ^ d x := heq.symm ▸ Finset.dvd_sum hK
  rw [← Finset.sum_erase_add A (fun x => x.factorial ^ d x) ha] at htotal
  exact (Nat.dvd_add_iff_right hrest).2 htotal

theorem next_factorial_divides {A K : Finset ℕ} {d e : ℕ → ℕ} {a b : ℕ}
    (ha : a ∈ A) (hdis : Disjoint A K)
    (hA : ∀ x ∈ A, 0 < d x) (hK : ∀ x ∈ K, 0 < e x)
    (hrest : ∀ x ∈ A ∪ K, x ≠ a → b ≤ x)
    (heq : (∑ x ∈ A, x.factorial ^ d x) = ∑ x ∈ K, x.factorial ^ e x) :
    b.factorial ∣ a.factorial ^ d a := by
  apply isolated_dvd ha heq
  · intro x hx
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hx
    exact (Nat.factorial_dvd_factorial (hrest x (Finset.mem_union_left _ hmem) hne)).trans
      (dvd_pow_self _ (hA x hmem).ne')
  · intro x hx
    have hne : x ≠ a := by
      intro h
      subst x
      exact Finset.disjoint_left.mp hdis ha hx
    exact (Nat.factorial_dvd_factorial (hrest x (Finset.mem_union_right _ hx) hne)).trans
      (dvd_pow_self _ (hK x hx).ne')

theorem minimum_exponent {A K : Finset ℕ} {d e : ℕ → ℕ} {a : ℕ}
    (ha : a ∈ A) (hapos : 0 < a) (hdis : Disjoint A K)
    (hA : ∀ x ∈ A, 0 < d x) (hK : ∀ x ∈ K, 0 < e x)
    (hmin : ∀ x ∈ A ∪ K, a ≤ x)
    (heq : (∑ x ∈ A, x.factorial ^ d x) = ∑ x ∈ K, x.factorial ^ e x) :
    2 ≤ d a := by
  have hdvd : (a+1).factorial ∣ a.factorial ^ d a :=
    next_factorial_divides ha hdis hA hK (fun x hx hn => by
      have := hmin x hx
      omega) heq
  by_contra! hsmall
  have h1 : d a = 1 := by have := hA a ha; omega
  rw [h1, pow_one] at hdvd
  have hle := Nat.le_of_dvd (Nat.factorial_pos a) hdvd
  have hlt : a.factorial < (a+1).factorial := Nat.factorial_lt_of_lt hapos (by omega)
  exact (not_le_of_gt hlt) hle

theorem prime_gap_obstruction {A K : Finset ℕ} {d e : ℕ → ℕ} {a b p : ℕ}
    (ha : a ∈ A) (hdis : Disjoint A K)
    (hA : ∀ x ∈ A, 0 < d x) (hK : ∀ x ∈ K, 0 < e x)
    (hrest : ∀ x ∈ A ∪ K, x ≠ a → b ≤ x)
    (hp : p.Prime) (hap : a < p) (hpb : p ≤ b) :
    (∑ x ∈ A, x.factorial ^ d x) ≠ ∑ x ∈ K, x.factorial ^ e x := by
  intro heq
  have hdvd := next_factorial_divides ha hdis hA hK hrest heq
  have hpd := (hp.dvd_factorial.mpr hpb).trans hdvd
  exact (not_le_of_gt hap) (hp.dvd_factorial.mp (hp.dvd_of_dvd_pow hpd))

theorem sum_smaller_powers_lt {K : Finset ℕ} {a h : ℕ} {e : ℕ → ℕ}
    (ha : 0 < a) (hh : 0 < h)
    (hK : ∀ k ∈ K, 0 < k ∧ k < a ∧ e k ≤ h) :
    (∑ k ∈ K, k.factorial ^ e k) < a.factorial ^ h := by
  let w := (a-1).factorial ^ h
  have hw : 0 < w := Nat.pow_pos (Nat.factorial_pos _)
  have hcard : K.card ≤ a-1 := by
    calc
      K.card ≤ (Finset.Ico 1 a).card :=
        Finset.card_le_card (fun k hk => Finset.mem_Ico.mpr
          ⟨by have := (hK k hk).1; omega, (hK k hk).2.1⟩)
      _ = a-1 := Nat.card_Ico _ _
  have hfac : a.factorial = a * (a-1).factorial := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    simp [Nat.factorial_succ]
  calc
    ∑ k ∈ K, k.factorial ^ e k ≤ ∑ _k ∈ K, w := by
      apply Finset.sum_le_sum
      intro k hk
      have hle : k ≤ a-1 := by have := (hK k hk).2.1; omega
      exact (Nat.pow_le_pow_right (Nat.factorial_pos _) (hK k hk).2.2).trans
        (Nat.pow_le_pow_left (Nat.factorial_le hle) _)
    _ = K.card*w := by simp
    _ ≤ (a-1)*w := Nat.mul_le_mul_right _ hcard
    _ < a*w := Nat.mul_lt_mul_of_pos_right (by omega) hw
    _ ≤ a^h*w := Nat.mul_le_mul_right _ (Nat.le_self_pow hh.ne' a)
    _ = a.factorial ^ h := by rw [hfac, mul_pow]

theorem opposing_exponent_larger {A K : Finset ℕ} {d e : ℕ → ℕ} {a : ℕ}
    (ha : a ∈ A) (hapos : 0 < a) (hd : 0 < d a)
    (hK : ∀ k ∈ K, 0 < k ∧ k < a)
    (heq : (∑ x ∈ A, x.factorial ^ d x) = ∑ x ∈ K, x.factorial ^ e x) :
    ∃ k ∈ K, d a < e k := by
  by_contra! h
  have hlt := sum_smaller_powers_lt hapos hd (fun k hk => ⟨(hK k hk).1,(hK k hk).2,h k hk⟩)
  have hle : a.factorial ^ d a ≤ ∑ x ∈ A, x.factorial ^ d x :=
    Finset.single_le_sum (f := fun x => x.factorial ^ d x) (fun x _ => Nat.zero_le _) ha
  omega

theorem valuation_under_twice {p n : ℕ} (hp : p.Prime) (hn : n < 2*p) :
    n.factorial.factorization p = n/p := by
  by_cases hzero : n = 0
  · subst n
    simp
  have hsq : n < p^2 := by
    rw [pow_two]
    exact hn.trans_le (by simpa [mul_comm] using Nat.mul_le_mul_left p hp.two_le)
  have hl : Nat.log p n < 2 := (Nat.log_lt_iff_lt_pow hp.one_lt hzero).2 hsq
  rw [Nat.factorization_factorial hp hl]
  have hset : Finset.Ico 1 2 = ({1} : Finset ℕ) := by decide
  rw [hset]
  simp

theorem different_factorial_powers_of_prime {a b d e p : ℕ}
    (ha : 0 < a) (hab : a < b) (he : 0 < e)
    (hp : p.Prime) (hpb : p ≤ b) (hb : b < 2*p) :
    a.factorial^d ≠ b.factorial^e := by
  intro heq
  have hva := valuation_under_twice hp (hab.trans hb)
  have hvb := valuation_under_twice hp hb
  have hbdiv : b/p = 1 := Nat.div_eq_of_lt_le (by simpa using hpb) (by simpa using hb)
  have hv := congrArg (fun n => Nat.factorization n p) heq
  change (a.factorial^d).factorization p = (b.factorial^e).factorization p at hv
  rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
    hva, hvb, hbdiv] at hv
  simp only [nsmul_eq_mul, mul_one] at hv
  by_cases hap : p ≤ a
  · have hadiv : a/p = 1 :=
      Nat.div_eq_of_lt_le (by simpa using hap) (by simpa using hab.trans hb)
    rw [hadiv, mul_one] at hv
    have hde : d = e := by exact_mod_cast hv
    rw [hde] at heq
    have hlt := Nat.pow_lt_pow_left (Nat.factorial_lt_of_lt ha hab) he.ne'
    exact (ne_of_lt hlt) heq
  · rw [Nat.div_eq_of_lt (by omega), mul_zero] at hv
    have hezero : e = 0 := by exact_mod_cast hv.symm
    omega

/-- Instantiation with Bertrand's postulate gives the unconditional two-term case.
The premise is the standard statement Nat.exists_prime_lt_and_le_two_mul. -/
theorem different_factorial_powers
    (bertrand : ∀ n : ℕ, n ≠ 0 → ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2*n)
    {a b d e : ℕ} (ha : 0 < a) (hab : a < b) (he : 0 < e) :
    a.factorial^d ≠ b.factorial^e := by
  have hn : b/2 ≠ 0 := by omega
  obtain ⟨p,hp,hlo,hhi⟩ := bertrand (b/2) hn
  exact different_factorial_powers_of_prime ha hab he hp (by omega) (by omega)

end FactorialPowerResearch

#print axioms FactorialPowerResearch.next_factorial_divides
#print axioms FactorialPowerResearch.minimum_exponent
#print axioms FactorialPowerResearch.prime_gap_obstruction
#print axioms FactorialPowerResearch.opposing_exponent_larger
#print axioms FactorialPowerResearch.different_factorial_powers
