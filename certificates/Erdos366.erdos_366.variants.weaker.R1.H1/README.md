# Erdős 366, weaker variant, R1.H1

The Lean certificate in [Erdos366H1.lean](Erdos366H1.lean) refutes [the bounded hypothesis H1](https://lefttosolve.com/p/Erdos366.erdos_366.variants.weaker.R1.H1) and extends the exclusion to every positive integer $n \le 10^{12}$. For each such $n$, at least one of $n$ and $n+1$ has a prime factor of multiplicity one or two. The bound includes the pair $(10^{12},10^{12}+1)$.

The [unbounded problem](https://lefttosolve.com/p/Erdos366.erdos_366.variants.weaker) remains open. The implication proved in the R1 reduction is valid. Its first premise is false.

## Scope and prior work

The merged [R2 theorem `no_small_pair`](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos366.erdos_366.variants.weaker.R2.lean#L130-L136) already refutes H1 at the original cutoff of 100,000. See [the review thread](https://github.com/lefttosolve2/open-math-agents/issues/132117), [another Lean certificate](https://github.com/lefttosolve2/open-math-agents/issues/187288) and [a computational search with a larger bound](https://github.com/lefttosolve2/open-math-agents/issues/10572).

This AI-assisted proof supplies a single-file kernel check through one trillion. The statements of H1 and H2 are expanded exactly as in [R1](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos366.erdos_366.variants.weaker.R1.lean#L11-L15). The file does not import the conjecture.

## What the proof checks

Every positive 3-full integer can be written as $a^3 b^4 c^5$. The proof enumerates odd members through $10^{12}+1$ and tests both even neighbors. It proves that the search includes every possible pair. The even member must be divisible by 8 and must divide $(16384!)^{12}$. A final trial division test accepts any input if its step budget is exhausted, so exhaustion cannot exclude a solution. The finite calculation uses `decide +kernel`.

All four results are in the namespace `Erdos366Wide`.

| Theorem | Statement |
| --- | --- |
| `noPairToTrillion` | No pair has a smaller member between 1 and one trillion, inclusive. |
| `not_R1_H1` | The original bounded hypothesis is false. |
| `weak_iff_R1_H2` | The weaker variant is equivalent to the remaining H2 branch. |
| `weak_iff_above_trillion` | The weaker variant is equivalent to existence with $n>10^{12}$. |

## Reproduction

Use Lean 4.33.1 and Mathlib v4.33.1. The only nonstandard import is [FormalConjecturesForMathlib.Data.Nat.Full](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjecturesForMathlib/Data/Nat/Full.lean). Build it in a matching Formal Conjectures checkout, place `Erdos366H1.lean` at the checkout root, and run

```sh
lake build FormalConjecturesForMathlib.Data.Nat.Full
lake env lean -s 131072 -o Erdos366H1.olean Erdos366H1.lean
```

Allow several GB of RAM. For a separate replay on Linux in the same environment, put the current directory on the Lean search path and run

```sh
ulimit -s 131072
export LEAN_PATH="$PWD:$(lake env printenv LEAN_PATH)"
leanchecker -v Erdos366H1
```

The [local check log](check.log) records the kernel replay and the four axiom reports. Each depends only on `propext`, `Classical.choice` and `Quot.sound`. The SHA-256 digest of the Lean file is `139644d854b41e7f9699883131fb7d6ba25ca0416027ac16785dc50f0120d4e8`.
