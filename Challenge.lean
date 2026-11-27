/-
Copyright 2026 The Formal Conjectures Authors.
Modifications Copyright 2026 Ronak Patel / Avon Labs.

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
# Ben Green's Open Problem 95: sums of two palindromes

*References:*
- [Gr24] [Green, Ben. "100 open problems." (2024).](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.95)
- [CLB18] Cilleruelo, J., Luca, F. and Baxter, L., *Every positive integer is a sum of three
  palindromes*. Math. Comp. 87 (2018), 3023--3055.
  [arXiv:1602.06208](https://arxiv.org/abs/1602.06208)
- [Za24] Zakharov, D., *Most integers are not a sum of two palindromes*. Math. Proc. Cambridge
  Philos. Soc. 177 (2024), 363--366. [arXiv:2402.10808](https://arxiv.org/abs/2402.10808)

The two statements `Green95.green_95` and `Green95.green_95.variants.zakharov` and the
definitions `Green95.IsPalindrome`, `Green95.sumsOfTwo`, `Green95.sumsOfTwoPositive` are copied
verbatim from `FormalConjectures/GreensOpenProblems/95.lean` in `google-deepmind/formal-conjectures`
(commit `f606af160664c5a10952e9a957b100a1cd45bbeb`; that file is identical to the one at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`). `Set.partialDensity` and `Set.lowerDensity` are copied
verbatim (definitions and docstrings) from `FormalConjecturesForMathlib/Data/Set/Density.lean` at the
same commit, because a Palomar Challenge file cannot import `formal-conjectures`. The attributes
`@[category ...]` and `@[AMS ...]` of the upstream file are omitted, and `public import
FormalConjecturesUtil` is replaced by `public import Mathlib`.

The mathematics is due to Zakharov [Za24, Theorem 1]; the Solution is a Lean formalization of it.
-/

@[expose] public section

open Filter

namespace Set

/--
Given a set `S` and an element `b` in an order `β`, where all intervals bounded above are finite,
we define the partial density of `S` (relative to a set `A`) to be the proportion of elements in
`{x ∈ A | x < b}` that lie in `S ∩ A`.

This definition was inspired from https://github.com/b-mehta/unit-fractions
-/
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/--
Given a set `S` in an order `β`, where all intervals bounded above are finite, we define the lower
density of `S` (relative to a set `A`) to be the liminf of the partial densities of `S`
(relative to `A`) for `b → ∞`.
-/
noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b

end Set

namespace Green95

/--
`IsPalindrome g m` says that the base-`g` digits of `m` read the same in both directions.

Since `Nat.digits g 0 = []`, the number $0$ is a palindrome. This is the convention of
[CLB18, Section 2]. For $g \le 1$ every number is a palindrome, so only bases $g \ge 2$ are of
interest.
-/
def IsPalindrome (g m : ℕ) : Prop :=
  (Nat.digits g m).reverse = Nat.digits g m

/-- `sumsOfTwo g` is the set of numbers $p + q$ with $p, q$ base-`g` palindromes ($0$ allowed). -/
def sumsOfTwo (g : ℕ) : Set ℕ :=
  {n | ∃ p q, IsPalindrome g p ∧ IsPalindrome g q ∧ p + q = n}

/--
`sumsOfTwoPositive g` is the set of numbers $p + q$ with $p, q$ positive base-`g` palindromes.
This is the convention of [Za24], where palindromes are positive.
-/
def sumsOfTwoPositive (g : ℕ) : Set ℕ :=
  {n | ∃ p q, 0 < p ∧ 0 < q ∧ IsPalindrome g p ∧ IsPalindrome g q ∧ p + q = n}

/--
Are a positive proportion of positive integers a sum of two palindromes?

[Gr24] adds: "Of course one must specify a base $g$ (say $g = 10$) in which one is working." We
state the question in every base $g \ge 2$ and read "a positive proportion" as positive lower
density. Whether $0$ counts as a palindrome does not change the density.

The answer is no: Zakharov showed that the number of $n < X$ which are sums of two base-$g$
palindromes is at most $X / \log^c X$ [Za24, Theorem 1], see `green_95.variants.zakharov`.
-/
theorem green_95 : ∀ g : ℕ, 2 ≤ g → ¬ 0 < (sumsOfTwo g).lowerDensity := by
  sorry

/--
**Zakharov's theorem.** For every integer $g \ge 2$ there is a constant $c > 0$ such that, for all
large $X$, the number of $n < X$ which are a sum of two positive base-$g$ palindromes is at most
$X / \log^c X$ [Za24, Theorem 1]. We state it for integer $X$. This answers the question of
[CLB18], who had proved an upper bound $c X$ with $c < 1$ for $g \ge 3$ [CLB18, Theorem 1.4].
-/
theorem green_95.variants.zakharov :
    ∀ g : ℕ, 2 ≤ g → ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      ((sumsOfTwoPositive g ∩ Set.Iio X).ncard : ℝ) ≤ (X : ℝ) / Real.log X ^ c := by
  sorry

end Green95
