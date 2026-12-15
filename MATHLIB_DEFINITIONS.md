# What the declarations count

The exact definitions in [Challenge.lean](Challenge.lean) are also the prefix copied from [Defs](Resolution/Defs.lean). They import only Mathlib. The solution has no import of the challenge. The five declaration types are compared by Lean's comparator and also scanned textually by `scripts/audit.py`.

| Object | Meaning and check |
|---|---|
| `Word n` | A function from `Fin n` to `Fin 2`. Digits are cast from their values 0 and 1. The pair space has size $4^n$. |
| `value` | The real polynomial multiplied by the base. `reading_step` verifies the normalized recurrence. |
| `exactP` and `seenP` | Cardinality of an ordered pair subtype, divided in the reals by $4^n$. These are finite types. `pair_eq` explicitly uses `Nat.card_eq_fintype_card` and sums squared fiber masses. |
| `label` | Integer floor after scaling and translation. `same_cell` gives the strict unit bound. `threshold` places the lower of two witnesses exactly at a left endpoint, including negative shifts or values when relevant. |
| `info` and `retained` | Elementary real expressions. `basics` ensures $0<p\le q\le 1/2$ in every use, so division by zero is excluded. `scoreRatio` proves the rational expression used in the proof. |
| `Resolves` and `Fades` | Full predicates in the challenge. `threshold` proves necessity as well as sufficiency of the positive integer threshold. `eventually_false` places the length cutoff outside the quantifier over shifts. |
| `Word n ≃ Word n` | A bijective relabelling. The same bijection is applied to both words and preserves equality in both directions. |

## Pinned Mathlib references

- [Natural cardinality and comparison to the cardinality of a finite type](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/SetTheory/Cardinal/Finite.lean#L39-L46).
- [Integer floor](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Algebra/Order/Floor/Defs.lean#L248) and [the half-open interval characterization](https://github.com/leanprover-community/mathlib4/blob/065356127b1dc0016f66b7283ce0ce2c4055aa55/Mathlib/Algebra/Order/Floor/Ring.lean#L141).
- [The reused divisibility count](CoincidenceCount/Defs.lean) occurs only in proofs. `Resolution.count_identity` connects it to the definition of `exactP` under explicit positivity, monicity, irreducibility and root hypotheses.
