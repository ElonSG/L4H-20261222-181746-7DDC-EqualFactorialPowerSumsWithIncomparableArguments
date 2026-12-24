# Partial research on equal factorial-power sums

The frozen target at upstream commit
`93b3fb45dc7c2128a337bbeecc45581c0147f242` and digest
`f764c8e7c67447222c2c5f9b0ba81d6bbbe01a865292a49f9f92d5f98dcdc938`
asks whether disjoint nonempty finite sets of pairwise divisibility-incomparable
positive indices can have equal sums of positive powers of their factorials.
These results leave the unrestricted existence question open.

## Checked mathematical consequences

All the following results compile in Lean 4.35.0 with pinned Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`, using only propext,
Classical.choice and Quot.sound.

* **Exact prefix criterion** (`Prefix.lean`). For every cutoff $b$, discard
  terms whose argument is at least $b$. The remaining two signed prefix sums
  must be congruent modulo $b!$. These congruences for all natural $b$ are
  equivalent to the original equality of sums. Necessity follows because every
  omitted factorial power is divisible by $b!$. For sufficiency take $b$ so large
  that it exceeds every argument and both original sums, using $b!\ge b$.
  Then the congruence modulo $b!$ forces equality. The theorem
  `FactorialPowerResearch.exact_prefix_reduction` preserves every other
  condition of the frozen target.
* **Two smallest indices** (`Necessary.lean`, `SmallestPair.lean`). If
  $a<b$ are respectively the smallest and second-smallest arguments and the
  exponent at $a$ is $d$, then $b!\mid(a!)^d$. Consequently $d\ge2$ and no
  prime lies in $(a,b]$. In particular $b$ is composite, so all-prime arguments
  cannot yield a solution.
* **At least three terms** (`Singleton.lean`). Two distinct positive
  factorial arguments cannot have equal positive powers. For $a<b$, take a
  prime $p$ with $b/2<p\le b$ from Bertrand's postulate. Its valuation in
  $b!$ is one. Its valuation in $a!$ is either zero or one. Equality of
  powers therefore either immediately contradicts positivity or forces equal
  exponents, after which strict growth of factorial gives a contradiction.
  The proof uses Mathlib's actual Bertrand theorem and Legendre's
  factorization formula. The theorem `noTwoSingletons` consequently rules
  out two terms in the proposed equality.
* **Exponent inversion** (`Necessary.lean`). If the largest argument is $a$ on
  one side with exponent $d>0$, there must be an argument on the opposite
  side with exponent strictly larger than $d$. Otherwise each term on the
  opposite side is at most $((a-1)!)^d$, and there are at most $a-1$ such
  terms. Their sum is strictly smaller than $(a!)^d$.
* **Prime valuations** (`Valuation.lean`). No prime can have a unique strictly
  smallest valuation among all terms of an equality. If all arguments lie
  in $[p,2p)$ for a prime $p$, the valuation at $p$ of each factorial power
  equals its exponent. Thus in this case a unique least exponent is also
  impossible.

To replay the Lean proofs, use a pinned Mathlib environment with
`Mathlib.NumberTheory.Bertrand` available on `LEAN_PATH` and run
`sh verify_lean.sh`. The script copies the frozen upstream target and the
research sources into a temporary working directory and prints the eight
principal declarations' transitive axioms.

## Exact searches

`prefix_search_opt.py` fixes the smallest argument on the positive side
(swapping the two sides if necessary), starts its exponent at two, and inserts
successive larger arguments in order. A partial signed sum must be divisible
by the factorial of the next argument. If it fails this test, all larger
arguments fail as well. Distinct and pairwise divisibility-incomparable
arguments are enforced at every step. When only one term may remain, an
exact dictionary lookup checks its possible powers and signs. All arithmetic
is exact.

Completed searches with no witnesses:

| Largest index | Largest exponent | Maximum terms | Roots | Explored states |
|---:|---:|---:|---:|---:|
| 24 | 8 | 6 | 161 | 1,143,757 |
| 200 | 40 | 3 | 7,761 | 1,088,101 |

```sh
python3 prefix_search_opt.py 24 8 6 10000000
python3 prefix_search_opt.py 200 40 3 15000000
```

The smaller case with indices at most eight, exponents at most three and
at most four terms was also independently checked by direct enumeration of
5,148 admissible signed assignments. None had sum zero.

`search.py` additionally compared all admissible singleton and two-term
sums from 928 powers (indices at most 42, exponents at most 35, values at
most 1500 bits), checking 362,022 pairs. At indices at most 22, exponent at
most 15 and values at most 850 bits it also checked 2,579,946 three-term
sums against singleton and pair sums. A separate balanced factorial
expansion search considered smallest arguments up to 1000 with exponents up
to 20 and up to 100 consecutive larger indices with exponent one. No
witness was found in these specified classes.

```sh
python3 search.py
```

These are computational range checks, with the pruning rule justified by the
formal prefix theorem. They are not a Lean proof of the whole bounded search
space. In particular they do not prove nonexistence for arbitrary indices,
exponents or numbers of terms.

## Parity of the minimum two-adic valuation

In `Parity.lean`, `valuation_count_parity` applies to equal sums of positive
integers. If all terms have two-adic valuation at least a common index, the
counts of terms with valuation exactly that index on each side have the same
parity. Their total is even by `minimum_count_is_even`. Reducing modulo the
next power of two, a term at the index contributes the common power of two,
and every term of higher valuation contributes zero.

An odd number of terms attaining the minimum excludes a factorial-power
equality. The unrestricted existence question remains open.

To reproduce with the pinned library path, run from the topic root:

```sh
elan run leanprover/lean4:v4.35.0 lean -DwarningAsError=true research/factorial-power-prefix/Parity.lean
```

## Remaining question and sources

Can some prime or factorial cutoff guarantee an incompatible signed prefix
congruence for every nonempty candidate, or can one construct an explicit
candidate satisfying those congruences at all cutoffs? For a negative solution
one needs a general obstruction beyond the necessary conditions proved here.

The problem is Hidden-246's
[MathOverflow question 510636](https://mathoverflow.net/questions/510636/factorial-power-sum-equation-with-no-divisibility-relations).
The related source by Saša Novaković,
[Diophantine equations involving powers of factorials](https://arxiv.org/pdf/2509.18860v1),
Theorems 1.1 through 1.4 on page two, concerns different equations with two
parameters and specified exponents. The results here were developed
independently using Mathlib arithmetic and combinatorial lemmas.

New research materials and proof contributions are offered under CC BY 4.0.
