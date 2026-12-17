# palomar-oeis-a166944

A Lean 4 / Mathlib proof of a local theorem about Shevelev's sequence
[OEIS A166944](https://oeis.org/A166944), in the definitions of
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/OEIS/166944.lean`).

`a(1) = 2`, `a(n) = a(n-1) + gcd(n, a(n-1))` for even `n`, `a(n) = a(n-1) + gcd(n-2, a(n-1))` for
odd `n`, and `d(n) = a(n) - a(n-1)`.

**Theorem** (`OeisA166944.conjecture.variants.twin_of_gap`). Let `n₀ ≥ 1` be an index with
`a(n₀) = n₀ + 1 + u`, `u` odd, `u ≥ 5`, `n₀ < u + 4`, and let `n₁` be the first later index with
`d(n₁) > 1`. If `(n₁ - n₀)² > 4(u + 2)`, then `d(n₁) = u + 2`, `n₁ = u + 4`, and `d(n₁)` is the
greater of a pair of twin primes.

## What is not proved

Shevelev's conjecture (arXiv:0910.4676), that every record of `d` above 5 is the greater of a pair
of twin primes. In arXiv:0911.5478 Shevelev derives it from an unproved observation about the last
stretch before each main increment. The theorem here is a local form of that mechanism: the
hypothesis is on one stretch, and it is not known to hold at every record.

## Files

- `Challenge.lean`: the definitions copied from formal-conjectures and the statement.
- `Solution.lean`: the same, with the proof.
- `A166944.lean`: the structure theorems, from
  [QuantQJ/a166944-lean](https://github.com/QuantQJ/a166944-lean), ported to the module system.

Lean 4.35.0, Mathlib v4.35.0. The theorem depends only on `propext`, `Classical.choice`,
`Quot.sound`. Apache-2.0.

## Feedback

Issues are welcome on this repository.
