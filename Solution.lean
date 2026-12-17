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
public import A166944

/-!
# Solution: twin primes from a long gap in OEIS A166944

The definitions and the statement are the text of `Challenge.lean`. `a_eq` and `d_eq` identify
these definitions with the ones of module `A166944` for `n ≥ 1` and `n ≥ 2`; the theorem is then
`A166944.twin_of_gap`.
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

theorem a_succ_succ (k : ℕ) :
    a (k + 2) = a (k + 1) + A166944.step (k + 2) (a (k + 1)) := by
  show (if (k + 2) % 2 = 0 then a (k + 1) + Nat.gcd (k + 2) (a (k + 1))
    else a (k + 1) + Nat.gcd (k + 2 - 2) (a (k + 1))) = _
  unfold A166944.step
  split_ifs <;> rfl

theorem a_eq {n : ℕ} (hn : 1 ≤ n) : a n = A166944.a n := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [a_succ_succ, ih]
    rfl

theorem d_eq {n : ℕ} (hn : 2 ≤ n) : d n = A166944.d n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have h1 : a (k + 2) = A166944.a (k + 2) := a_eq (by omega)
  have h2 : a (k + 1) = A166944.a (k + 1) := a_eq (by omega)
  have h3 : A166944.a (k + 2) = A166944.a (k + 1) + A166944.d (k + 2) :=
    A166944.a_succ (n := k + 1) (by omega)
  show a (k + 2) - a (k + 1) = A166944.d (k + 2)
  omega

/-- A local form of the mechanism of Shevelev (arXiv:0911.5478). Let `n₀ ≥ 1` be an index with
`a(n₀) = n₀ + 1 + u`, `u` odd, `u ≥ 5`, `n₀ < u + 4`, and let `n₁` be the first index after `n₀`
with `d(n₁) > 1`. If the stretch between them is longer than `2 √(u + 2)`, then
`d(n₁) = u + 2`, `n₁ = u + 4`, and `d(n₁)` is the greater of a pair of twin primes. -/
theorem conjecture.variants.twin_of_gap {n₀ n₁ u : ℕ} (h₀ : 1 ≤ n₀)
    (hval : a n₀ = n₀ + 1 + u) (hodd : Odd u) (hu : 5 ≤ u) (hroom : n₀ < u + 4)
    (hlt : n₀ < n₁) (hflat : ∀ m, n₀ < m → m < n₁ → d m = 1) (hjump : 1 < d n₁)
    (hgap : 4 * (u + 2) < (n₁ - n₀) ^ 2) :
    d n₁ = u + 2 ∧ n₁ = u + 4 ∧ IsGreaterTwinPrime (d n₁) := by
  have S : A166944.State n₀ u := ⟨h₀, by rw [← a_eq h₀]; exact hval, hodd, hu, hroom⟩
  have J : A166944.NextJump n₀ n₁ :=
    ⟨hlt, fun m h1 h2 => by rw [← d_eq (by omega)]; exact hflat m h1 h2,
      by rw [← d_eq (by omega)]; exact hjump⟩
  obtain ⟨hp, hp2, hn, hd⟩ := A166944.twin_of_gap S J hgap
  have hd' : d n₁ = u + 2 := by rw [d_eq (by omega)]; exact hd
  refine ⟨hd', hn, ?_⟩
  rw [hd']
  exact ⟨hp2, by simpa using hp⟩


end OeisA166944
