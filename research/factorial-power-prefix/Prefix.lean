import Necessary
import Mathlib.Data.Nat.ModEq

namespace FactorialPowerResearch

def prefixSum (S : Finset ℕ) (d : ℕ → ℕ) (b : ℕ) : ℕ :=
  ∑ x ∈ S.filter (fun x => x < b), x.factorial ^ d x

theorem sum_mod_prefix (S : Finset ℕ) (d : ℕ → ℕ)
    (hpos : ∀ x ∈ S, 0 < d x) (b : ℕ) :
    (∑ x ∈ S, x.factorial ^ d x) ≡ prefixSum S d b [MOD b.factorial] := by
  have hdvd : b.factorial ∣ ∑ x ∈ S.filter (fun x => ¬ x < b), x.factorial ^ d x := by
    apply Finset.dvd_sum
    intro x hx
    obtain ⟨hmem, hge⟩ := Finset.mem_filter.mp hx
    exact (Nat.factorial_dvd_factorial (by omega)).trans (dvd_pow_self _ (hpos x hmem).ne')
  have hmod := (Nat.modEq_zero_iff_dvd.mpr hdvd :
    (∑ x ∈ S.filter (fun x => ¬ x < b), x.factorial ^ d x) ≡ 0 [MOD b.factorial])
  unfold prefixSum
  have hadd := (Nat.ModEq.refl (n := b.factorial)
    (∑ x ∈ S.filter (fun x => x < b), x.factorial ^ d x)).add hmod
  rw [Finset.sum_filter_add_sum_filter_not S (fun x => x < b), add_zero] at hadd
  exact hadd

private theorem mem_le_sum {S : Finset ℕ} {d : ℕ → ℕ}
    (hpos : ∀ x ∈ S, 0 < d x) {x : ℕ} (hx : x ∈ S) :
    x ≤ ∑ y ∈ S, y.factorial ^ d y := by
  calc
    x ≤ x.factorial := Nat.self_le_factorial x
    _ ≤ x.factorial ^ d x := Nat.le_self_pow (hpos x hx).ne' _
    _ ≤ ∑ y ∈ S, y.factorial ^ d y :=
      Finset.single_le_sum (f := fun y => y.factorial ^ d y) (fun _ _ => Nat.zero_le _) hx

theorem prefix_characterization (A K : Finset ℕ) (d e : ℕ → ℕ)
    (hA : ∀ x ∈ A, 0 < d x) (hK : ∀ x ∈ K, 0 < e x) :
    (∑ x ∈ A, x.factorial ^ d x) = (∑ x ∈ K, x.factorial ^ e x) ↔
      ∀ b : ℕ, prefixSum A d b ≡ prefixSum K e b [MOD b.factorial] := by
  constructor
  · intro h b
    have ha := sum_mod_prefix A d hA b
    have hk := sum_mod_prefix K e hK b
    rw [h] at ha
    exact ha.symm.trans hk
  · intro h
    let sa := ∑ x ∈ A, x.factorial ^ d x
    let sk := ∑ x ∈ K, x.factorial ^ e x
    let b := sa+sk+1
    have hfa : A.filter (fun x => x < b) = A := by
      apply Finset.filter_eq_self.mpr
      intro x hx
      have hh : x ≤ sa := mem_le_sum hA hx
      dsimp [b]
      omega
    have hfk : K.filter (fun x => x < b) = K := by
      apply Finset.filter_eq_self.mpr
      intro x hx
      have hh : x ≤ sk := mem_le_sum hK hx
      dsimp [b]
      omega
    have hb := h b
    unfold prefixSum at hb
    rw [hfa,hfk] at hb
    change sa % b.factorial = sk % b.factorial at hb
    have hbsa : sa < b := by dsimp [b]; omega
    have hbsk : sk < b := by dsimp [b]; omega
    exact (Nat.mod_eq_of_lt (hbsa.trans_le (Nat.self_le_factorial b))).symm.trans
      (hb.trans (Nat.mod_eq_of_lt (hbsk.trans_le (Nat.self_le_factorial b))))

theorem exact_prefix_reduction :
    wishpool_target_prop ↔
      ∃ (A K : Finset ℕ) (d e : ℕ → ℕ),
        A.Nonempty ∧ K.Nonempty ∧ Disjoint A K ∧
        (∀ x ∈ A ∪ K, 0 < x) ∧
        (∀ x ∈ A ∪ K, ∀ y ∈ A ∪ K, x ≠ y → ¬ x ∣ y ∧ ¬ y ∣ x) ∧
        (∀ a ∈ A, 0 < d a) ∧ (∀ k ∈ K, 0 < e k) ∧
        ∀ b : ℕ, prefixSum A d b ≡ prefixSum K e b [MOD b.factorial] := by
  constructor
  · rintro ⟨A,K,d,e,h1,h2,h3,h4,h5,h6,h7,h8⟩
    exact ⟨A,K,d,e,h1,h2,h3,h4,h5,h6,h7,(prefix_characterization A K d e h6 h7).1 h8⟩
  · rintro ⟨A,K,d,e,h1,h2,h3,h4,h5,h6,h7,h8⟩
    exact ⟨A,K,d,e,h1,h2,h3,h4,h5,h6,h7,(prefix_characterization A K d e h6 h7).2 h8⟩

end FactorialPowerResearch

#print axioms FactorialPowerResearch.sum_mod_prefix
#print axioms FactorialPowerResearch.exact_prefix_reduction
