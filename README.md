# Green95: sums of two palindromes have density zero (Lean 4)

A Lean 4 / Mathlib formalization of Zakharov's theorem that, in every base `g >= 2`, the sums of two
base-`g` palindromes have density zero. This answers Problem 95 of Ben Green's list of 100 open
problems in the negative.

Submission to the Palomar registry: <https://submit.palomar-registry.org/>.
Licence: Apache-2.0 (see `LICENSE`).

## Credit and prior formal work

The mathematics is due to Dmitrii Zakharov, *Most integers are not a sum of two palindromes*,
Math. Proc. Cambridge Philos. Soc. 177 (2024), 363-366
([arXiv:2402.10808](https://arxiv.org/abs/2402.10808)). The problem is from Ben Green, *100 open
problems*, Problem 95, and was studied by Cilleruelo, Luca and Baxter
([arXiv:1602.06208](https://arxiv.org/abs/1602.06208)). No novelty is claimed.

**This is not the first formal proof of these statements.** Pull requests #3689
(`Green95.green_95.variants.zakharov`) and #3699 (`Green95.green_95`) in
`GuillaumeBAUD-coder/open-math-agents`, by another contributor, proved both target statements and
were merged on 2026-11-27, about 2:01 AM and 2:04 AM ET. The proof in this repository was produced
separately, does not use those pull requests, and was prepared afterwards.

## The compared theorems

`Challenge.lean` states, with `sorry`, the two declarations of `FormalConjectures/GreensOpenProblems/95.lean`
in `google-deepmind/formal-conjectures`:

```lean
theorem Green95.green_95 : ∀ g : ℕ, 2 ≤ g → ¬ 0 < (sumsOfTwo g).lowerDensity
theorem Green95.green_95.variants.zakharov :
    ∀ g : ℕ, 2 ≤ g → ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop,
      ((sumsOfTwoPositive g ∩ Set.Iio X).ncard : ℝ) ≤ (X : ℝ) / Real.log X ^ c
```

`Solution.lean` proves both. `comparator.json` lists both in `theorem_names`; Comparator checks that
each has the same type in the two files (and that the definitions they depend on agree) and that the proofs use
only `propext`, `Quot.sound` and `Classical.choice`.

In words. `IsPalindrome g m` says the base-`g` digits of `m` read the same in both directions (0 is a
palindrome); `sumsOfTwo g` is the set of sums `p + q` of two base-`g` palindromes and `sumsOfTwoPositive g`
the same with `p, q > 0`. `green_95` says that, for every base `g >= 2`, `sumsOfTwo g` does not have positive
lower density; `zakharov` is Zakharov's quantitative form: for some `c > 0` and all large `X`, fewer than
`X / (log X)^c` numbers below `X` are sums of two positive palindromes.

The definitions and statements are copied verbatim from the formal-conjectures commit
`f606af160664c5a10952e9a957b100a1cd45bbeb` (the file is identical to the one at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`). `Set.partialDensity` and `Set.lowerDensity` are copied
(definitions and docstrings) from `FormalConjecturesForMathlib/Data/Set/Density.lean` at the same commit,
because a Palomar Challenge may import only Lean core and Mathlib. Only the attributes
`@[category ...]` and `@[AMS ...]` are omitted.

## Proof architecture

All in `Solution.lean` (one module, about 2,300 lines), namespaces `Green95Local` and `LocalDensity`,
which re-declare the definitions so that the development can be read on its own:

1. Counting palindromes of a fixed digit length `n` (`palSet`, `card_palSet_le`: at most
   `(g - 1) * g ^ ((n - 1) / 2)`), and the cover of the sums of two palindromes below `g ^ k` by sums of
   palindrome sets of given lengths (`sumsOfTwoPositive_inter_Iio_pow_subset`).
2. The sumset bounds: `card_palSet_add_le_mul` (the trivial product bound for the sumset of the palindrome
   sets of lengths `n` and `m`) and `card_palSet_add_le_exp`, an exponential saving over the product when
   `m <= n`. Writing `d = n - m`, `L = d + 2`, `M = g ^ (2 * d + 4)`, `t = m / (2 * L) - 1`, and
   `μ = t / M`, we embed `t` disjoint length-`L` digit-block slots into the lower/upper halves of both
   palindromes (`blockEmb`, `halfPalSplitEquiv`), count the slots `S p q = |J_pq p q|` where `(p, q)` carries
   the target block pair `(blockA, blockB)`, and split `palSet g n × palSet g m` into **good** pairs
   (`S p q >= μ / 2`) and **bad** pairs (`S p q < μ / 2`):
   - *Good pairs (block-swap fiber collisions):* swapping `(blockA, blockB)` to `(blockA', blockB')` on any
     subset `U ⊆ J_pq p q` preserves `p + q` (`block_collision_lower`, `block_collision_upper`,
     `evalHalfPal_blockSwap_diff`) and maps the `2 ^ |J_pq p q|` subsets injectively into the representation
     fiber of `p + q`. Every sum represented by a good pair therefore has fiber size at least
     `2 ^ (μ / 2) >= exp (μ / 8)`, bounding the distinct sums from good pairs by `exp (-μ / 8) * |P| * |Q|`.
   - *Bad pairs (Chernoff-type moment estimate):* over the uniform product of the `t` independent block-pair
     slots, the exact generating-function identity `∑ (1/2) ^ (S p q) = |P| * |Q| * (1 - 1 / (2 * M)) ^ t`
     bounds the number of bad pairs (and hence their distinct sums) by `exp (-μ / 8) * |P| * |Q|`.
   Combining the two parts gives `|P + Q| <= 2 * exp (-t / (8 * g ^ (2 * d + 4))) * |P| * |Q|`.
3. Zakharov's summation over the lengths, giving the bound `X / (log X)^(1/10)` for large `X`
   (`zakharov_explicit_positive`, `green_95_zakharov`); the case where `0` counts as a palindrome
   (`zakharov_explicit_sumsOfTwo`); density zero (`green_95_hasDensity_zero`, `green_95_upperDensity_zero`,
   `green_95_lowerDensity_zero`) and `green_95` for the local definitions.
4. The last section declares the upstream names with the same bodies as in `Challenge.lean`, proves by `rfl`
   that they agree with the local ones (`GreenBridge`), and derives `Green95.green_95` and
   `Green95.green_95.variants.zakharov`.

## Scope and limitations

- Formalized: both target statements (and the stronger explicit and density forms above).
- Not formalized: the other two variants in the formal-conjectures file (Cilleruelo-Luca-Baxter: every
  positive integer is a sum of three palindromes in bases `g >= 5`, and the `x^(1 - c / sqrt(log x))` lower
  bound for sums of two palindromes).
- "A positive proportion" is read as positive lower density, as in formal-conjectures. Whether `0` counts as
  a palindrome does not change the density.
- Statement fidelity beyond the comparator: in the original Lean 4.33.1 file, two bridge theorems were
  stated with `type_of%` against the upstream declarations, so their types are the upstream types by
  construction; that was checked at the formal-conjectures toolchain. It has not been repeated on
  Lean 4.35.0, where formal-conjectures cannot be imported.

## Production and review

The Lean proof was produced by an AI agent pipeline (no human wrote the proof) as a Lean 4.33.1 file
(`Green95.green_95.lean`, SHA-256 `12f69a63ecbe3d160efe69d13c6682458c44654797d0cdb099bf5fee300be394`),
audited by an independent AI reviewer, and then ported to the module system on Lean `v4.35.0` / Mathlib
`v4.35.0` by an AI worker. No human has read the Lean source line by line. The port changes: the module
header; one line of one proof (a Mathlib change made `convert` close a goal that previously needed one more
step); and the final section, which now declares the upstream names directly instead of importing them. See
`PORT.diff` against the 4.33.1 file. Details are in `formalization.yaml`.

## Check it yourself

```bash
# toolchain: leanprover/lean4:v4.35.0 (see lean-toolchain), Mathlib v4.35.0 (see lake-manifest.json)
lake exe cache get
lake build                       # builds Challenge (two intentional sorry) and Solution
bash scripts/verify-comparator.sh   # Palomar's lake comparator: Lean kernel, NanoDa, con-ron (needs bwrap)
python3 scripts/check-lean-sources.py   # module header and 10,000-line cap
ruby scripts/validate-formalization.rb formalization.yaml
```

`Solution.lean` ends with `#print axioms` for the main theorems; each reports
`[propext, Classical.choice, Quot.sound]`.

The scripts under `scripts/` are copied from the Palomar template
(<https://github.com/PalomarRegistry/PalomarTemplate>, Apache-2.0).
