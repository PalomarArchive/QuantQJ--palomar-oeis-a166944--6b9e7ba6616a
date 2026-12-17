/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Challenge: twin primes from a long gap in OEIS A166944

The definitions `a`, `d` and `IsGreaterTwinPrime` are copied from
`google-deepmind/formal-conjectures`, file `FormalConjectures/OEIS/166944.lean`, namespace
`OeisA166944`, at commit `cd7eb4d653bce6ebc93280bd447895372ae17fc3`, with that file's licence
header. `public import FormalConjecturesUtil` is replaced by `public import Mathlib`, and the
other declarations of that file are not copied. The theorem `conjecture.variants.twin_of_gap` is
not in that file at that commit; it is proposed there as a solved variant of the open conjecture
(pull request 10734).
-/

@[expose] public section

namespace OeisA166944

/-- Defining recurrence for $a(n)$. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n + 2 =>
    let prev := a (n + 1)
    let idx := n + 2
    if idx % 2 = 0 then prev + Nat.gcd idx prev
    else prev + Nat.gcd (idx - 2) prev

/-- The difference sequence $d(n) = a(n) - a(n-1)$ for $n \ge 2$. -/
def d (n : ℕ) : ℕ := a n - a (n - 1)

/-- A prime $p$ is the greater of a twin prime pair if $p$ and $p - 2$ are both prime. -/
def IsGreaterTwinPrime (p : ℕ) : Prop := p.Prime ∧ (p - 2).Prime

/-- A local form of the mechanism of Shevelev (arXiv:0911.5478). Let `n₀ ≥ 1` be an index with
`a(n₀) = n₀ + 1 + u`, `u` odd, `u ≥ 5`, `n₀ < u + 4`, and let `n₁` be the first index after `n₀`
with `d(n₁) > 1`. If the stretch between them is longer than `2 √(u + 2)`, then
`d(n₁) = u + 2`, `n₁ = u + 4`, and `d(n₁)` is the greater of a pair of twin primes. -/
theorem conjecture.variants.twin_of_gap {n₀ n₁ u : ℕ} (h₀ : 1 ≤ n₀)
    (hval : a n₀ = n₀ + 1 + u) (hodd : Odd u) (hu : 5 ≤ u) (hroom : n₀ < u + 4)
    (hlt : n₀ < n₁) (hflat : ∀ m, n₀ < m → m < n₁ → d m = 1) (hjump : 1 < d n₁)
    (hgap : 4 * (u + 2) < (n₁ - n₀) ^ 2) :
    d n₁ = u + 2 ∧ n₁ = u + 4 ∧ IsGreaterTwinPrime (d n₁) := by
  sorry

end OeisA166944
