# Unconditional Logarithmic Improvements for Generalized Mahler $Z_{p/q}$-Numbers (Lean 4.36.0 + Mathlib)

[![Lean 4 Formal Verification](https://github.com/FWB1997/lean4-mahler-zpq/actions/workflows/ci.yml/badge.svg)](https://github.com/FWB1997/lean4-mahler-zpq/actions/workflows/ci.yml)

> [!IMPORTANT]
> **AI 署名与完成度声明 / Authorship & AI Transparency Notice**
>
> **本任务（数学思路构建、证明迭代、常数优化、论文撰写及全部 Lean 4 端到端形式化验证）几乎全部由 Gemini 4 neon 完成。**
>
> **This task — including mathematical proof construction, iterative refinement, constant optimization, paper drafting, and the complete end-to-end Lean 4 + Mathlib formalization — was almost entirely completed by Gemini 4 neon** (with human direction, curation, and release stewardship by **FWB1997**). Independent verification of mathematical soundness is provided directly by the **Lean 4.36.0 kernel** and automated GitHub Actions CI (`0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, exclusively standard foundational axioms `[propext, Classical.choice, Quot.sound]`).

---

## Overview

This repository contains the complete manuscript ([paper/mahler_zpq.md](paper/mahler_zpq.md)) and **end-to-end Lean 4.36.0 + Mathlib formalization** of **Paper I**:

> *Unconditional Logarithmic Improvements to Counting Bounds for Generalized Mahler $Z_{p/q}$-Numbers via Exact Perron–Foster–Lyapunov Twisted Transfer Operators*

For coprime integers $q \ge 2$ and $q < p < q^2$, a generalized Mahler $Z_{p/q}$-number is a positive real number $\xi > 0$ whose fractional parts satisfy $\{\xi (p/q)^n\} \in [0, 1/q)$ for all $n \ge 0$. Letting
$$Z_{p/q}(X) := \#\left\{\xi \in (0, X) : \left\{\xi \left(\frac{p}{q}\right)^n\right\} \in \left[0, \frac{1}{q}\right) \text{ for all } n \ge 0\right\},$$
Flatto (1992) and Flatto–Lagarias–Pollington (1995) established the upper bound $Z_{p/q}(X) = O(X^{\log_q(p/q)})$ (in particular $Z_{3/2}(X) = O(X^{\log_2(3/2)})$).

We formalize end-to-end in Lean 4.36.0 + Mathlib:

1. **Theorem 1 (`AdelicTransferMathlib.PaperI.theorem_1_mahler_3_2`)**: Unconditional logarithmic improvement for the classical Mahler $3/2$ problem via a $p_2$-skipping Perron–Markov pre-hitting certificate:
   $$Z_{3/2}(X) \;\ll\; X^{\log_2(3/2)} (\log X)^{-0.016036}.$$
2. **Theorem 2 (`AdelicTransferMathlib.PaperI.theorem_2_generalized_mahler_zpq`)**: Unconditional logarithmic improvement across the **entire sharp coprime parameter regime** $q \ge 2$, $q < p < q^2$, $\gcd(p, q) = 1$ (both prime and composite denominators $q$):
   $$Z_{p/q}(X) \;\ll_{p,q}\; X^{\log_q(p/q)} (\log X)^{-\delta(p,q)}$$
   with an explicit closed-form exponent $\delta(p, q) > 0$ (`deltaPQ_pos`).

---

## Exact Formal Definitions & Main Theorem Signatures

In `AdelicTransferMathlib/PaperI/ComplexOp.lean`, the Mahler $Z_{p/q}$-number set is defined directly over `ℝ` without auxiliary encodings or hidden assumptions:

```lean
/-- Exact Mahler `Z_{p/q}`-number predicate: `ξ > 0` and `{ξ (p/q)^n} < 1/q` for all `n ≥ 0`. -/
def IsZNumber (p q : ℕ) (ξ : ℝ) : Prop :=
  0 < ξ ∧ ∀ n : ℕ, Int.fract (ξ * ((p : ℝ) / (q : ℝ)) ^ n) < 1 / (q : ℝ)

/-- The set of `Z_{p/q}`-numbers strictly below `X`. -/
def ZSet (p q : ℕ) (X : ℝ) : Set ℝ :=
  {ξ : ℝ | ξ < X ∧ IsZNumber p q ξ}
```

In `AdelicTransferMathlib/PaperI/MainTheorems.lean`, the two end-to-end main theorems are proved with the following exact statements:

```lean
theorem theorem_1_mahler_3_2 :
    ∃ C X0 : ℝ, 0 < C ∧ 2 < X0 ∧
      ∀ X : ℝ, X0 ≤ X →
        (ZSet 3 2 X).Finite ∧
        ((ZSet 3 2 X).ncard : ℝ) ≤
          C * X ^ (Real.log ((3 : ℝ) / 2) / Real.log 2) *
          (Real.log X) ^ (-(0.016036 : ℝ))

theorem theorem_2_generalized_mahler_zpq
    (p q : ℕ) (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2) (hcop : Nat.Coprime p q) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 < X0 ∧
      ∀ X : ℝ, X0 ≤ X →
        (ZSet p q X).Finite ∧
        ((ZSet p q X).ncard : ℝ) ≤
          C * X ^ (Real.log ((p : ℝ) / q) / Real.log q) *
          (Real.log X) ^ (-(deltaPQ p q))
```

where `deltaPQ_pos` certifies `0 < deltaPQ p q` for every coprime $q < p < q^2$, and `delta_m32_gt` certifies `0.016036 < delta_m32` purely via Mathlib logarithm/exponential bounds (`Real.log_two_gt_d9`, `Real.log_three_lt_d9`, `Real.exp_bound'`, zero `native_decide`).

---

## Quick Verification

Prerequisite: [elan / Lean 4](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.36.0` from `lean-toolchain`) and Python 3.

```bash
lake exe cache get
lake build
python3 scripts/verify_lean4_repo.py --allow-mathlib
python3 scripts/verify_constants.py
```

`scripts/verify_lean4_repo.py --allow-mathlib` performs:
1. A static banned-syntax scan across all 6 `.lean` files (`sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`, `unsafe`, `partial`, `opaque`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `CSimp`, `extern`, `env_extension`).
2. A live `lake env lean MahlerZPQ.lean` kernel audit verifying `0` errors, `0` warnings, and exclusively standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`, or none) across all **26 exported theorems**.

---

## Complete Audited Theorem Inventory (`MahlerZPQ.lean`)

### Pure Lean 4 Core (`Init`-only: `AdelicTransfer/QRat.lean` & `AdelicTransfer/PaperI.lean`, 11 theorems)

| Theorem | Mathematical Content |
| :--- | :--- |
| `foster_lyapunov_drift_all_pq` | Exact Perron–Foster–Lyapunov drift $(\mathcal{P}_0 \varphi)(b) \le (q/p)\varphi(b) + q$ for all $2 \le q < p$ |
| `uniform_neutral_block_bound` | Uniform weighted-norm bound $\|M_{\mathrm{neut}}\|_{W\to W} \le 1 + K\beta$ independent of block length |
| `iterated_foster_lyapunov` | $n$-step iterated Foster–Lyapunov affine drift inequality |
| `equal_weight_diamond_all_pq` | Phase-independent equal-weight core diamond identity for all $q < p < 2q$ |
| `mobius_endpoint_max` | Möbius-ratio maximum-at-endpoints lemma on positive denominators |
| `R1_antitone` | Monotonicity of outer-region ratio $R_1(u)$ |
| `universal_contraction_all_pq` | Closed-form universal block contraction $r_0(p, q) = 1 - S/16$ across all coprime $q < p < q^2$ |
| `mahler32_perron_exact` | Exact Perron–Markov transition identity for Mahler $3/2$ |
| `mahler32_p2_skip_certificate` | Exact rational return table $p_0, \dots, p_{17}$, $\min_{3 \le n \le 17} p_n = p_8 = 3328/6561$, integer certificate $800000000000 < 894441^2$, and contraction $r_0 \le 962219/1000000$ |
| `coprime_remainder_lower_bound` | Coprime $q$-adic non-divisibility lower bound (prime and composite $q$) |
| `near_zero_run_bound_all_pq` | Exact integer run-length contraction $p^{t_1 - t_0} < q^{t_1}$ |

### End-to-End Mathlib Theorems (`AdelicTransferMathlib/PaperI/*.lean`, 15 theorems)

| Module | Theorem | Mathematical Content |
| :--- | :--- | :--- |
| `ComplexOp.lean` | `zNumber_unique_in_unit_interval` | At most one $Z_{p/q}$-number in each unit interval $[m, m+1)$ |
| `ComplexOp.lean` | `psiZMod_injective` | Injectivity of $\Psi_k^{(p,q)} : \Sigma_{p/q}^{(k)} \to \mathbb{Z}/q^k\mathbb{Z}$ |
| `ComplexOp.lean` | `exact_fourier_identity` | Exact identity relating $\widehat{\mu_{p/q, k}}(r)$ to $(\mathcal{P}_{\theta_0}\cdots\mathcal{P}_{\theta_{k-1}}\varphi)(1/q)$ |
| `ComplexOp.lean` | `foster_lyapunov_drift_real` | Real-valued Foster–Lyapunov inequality on $(0, 1/q]$ |
| `ComplexOp.lean` | `core_diamond_all_pq` | Phase-independent return diamonds for both $D = 1$ and $D \ge 2$ (Dirichlet kernel) |
| `ComplexOp.lean` | `good_block_contraction_all_pq` | Universal good-block operator contraction $1 - S/16$ in $\mathcal{B}_W$ |
| `ComplexOp.lean` | `mahler32_good_block_contraction` | Mahler $3/2$ $p_2$-skipping good-block contraction $962219/1000000$ |
| `LogAndPoisson.lean` | `near_zero_run_contraction` | Real-logarithm run-length bound $t_0 > \rho_{p,q} t_1$ |
| `LogAndPoisson.lean` | `uniform_fourier_decay` | Uniform pointwise decay $\|\widehat{\mu_{p/q, k}}(r)\| \le C_2 ((v_q(r) + C_0)/k)^{c_2}$ |
| `LogAndPoisson.lean` | `subgroup_poisson_summation` | Exact subgroup Poisson summation over $H_v = q^v \mathbb{Z}/q^k \mathbb{Z}$ |
| `LogAndPoisson.lean` | `poisson_counting_bound` | Geometric shell summation bound on $|Z_{p/q}(X)|$ |
| `MainTheorems.lean` | `deltaPQ_pos` | Strict positivity $\delta(p, q) > 0$ for all coprime $q < p < q^2$ |
| `MainTheorems.lean` | `theorem_2_generalized_mahler_zpq` | **End-to-End Theorem 2** for all coprime $q < p < q^2$ |
| `MainTheorems.lean` | `delta_m32_gt` | Rigorous Mathlib bound $\delta_{3/2} > 0.016036$ |
| `MainTheorems.lean` | `theorem_1_mahler_3_2` | **End-to-End Theorem 1** for Mahler $3/2$ with explicit exponent $-0.016036$ |

---

## Repository Layout

```text
.
├── lean-toolchain                                      # leanprover/lean4:v4.36.0
├── lakefile.toml                                       # Self-contained Lake config (pinned Mathlib v4.36.0)
├── lake-manifest.json                                  # Exact upstream Git dependency pins
├── MahlerZPQ.lean                                      # Root audit & library entrypoint (all 26 #print axioms)
├── AdelicTransfer/
│   ├── QRat.lean                                       # Pure Lean 4 (Init-only) exact ordered-field rationals
│   └── PaperI.lean                                     # Pure Lean 4 (Init-only) core theorems & rational certificates
├── AdelicTransferMathlib/
│   └── PaperI/
│       ├── ComplexOp.lean                              # Steps 1-4: IsZNumber, ZSet, M_op, P_op, return diamonds, contraction
│       ├── LogAndPoisson.lean                          # Steps 5-6: v_q(r), run-length decay, subgroup Poisson summation
│       └── MainTheorems.lean                           # End-to-end Theorems 1 & 2 (theorem_1_mahler_3_2, theorem_2_generalized_mahler_zpq)
├── paper/
│   └── mahler_zpq.md                                   # Complete self-contained Paper I manuscript
├── scripts/
│   ├── verify_lean4_repo.py                            # Zero-dependency anti-cheat & #print axioms verifier
│   └── verify_constants.py                             # Standalone exact-rational (fractions.Fraction) audit script
├── .github/workflows/ci.yml                            # Automated GitHub Actions Lean 4.36.0 + Mathlib CI
├── LICENSE                                             # MIT License
└── README.md
```

---

## Scope, Limitations & Literature Context

- **Logarithmic vs. Power-Saving Barrier**: Because the unconditional contiguous near-zero run lemma extracts $Q \asymp \log k$ disjoint good blocks from a length-$k$ orbit, the transfer operator yields polynomial decay $k^{-c_2}$ in the frequency shell length and therefore stops at logarithmic-power savings $(\log X)^{-\delta(p,q)}$. Section 4 of [paper/mahler_zpq.md](paper/mahler_zpq.md) documents the exact structural obstructions separating this approach from power-saving bounds (including the two-block constant-slope obstacle, global/localized $L^2$ and $L^4$ energy barriers, and the exact multi-scale diophantine repulsion threshold).
- **Literature & Preprint Note**: In peer-reviewed literature through 2026, Flatto (1992) and Flatto–Lagarias–Pollington (1995) remain the published counting bounds for $Z_{p/q}(X)$. We note transparently that an unrefereed preprint dated December 19, 2026 (`hexagon:2612.03991v1`) claims a power-saving bound for Mahler $Z$-numbers. This repository provides a completely self-contained, elementary, and machine-checked Lean 4 + Mathlib proof of unconditional logarithmic improvements across the entire sharp coprime family $q < p < q^2$.

---

## References

- K. Mahler, *"An unsolved problem on the powers of $3/2$"*, J. Austral. Math. Soc. **8** (1968), 313-321.
- A. D. Pollington, *"Progressions arithmétiques généralisées et le problème des $(3/2)^n$"*, C. R. Acad. Sci. Paris Sér. I Math. **292** (1981), 383-384.
- L. Flatto, *"$Z$-numbers and $\beta$-transformations"*, Contemp. Math. **135** (1992), 185-201.
- L. Flatto, J. C. Lagarias, and A. D. Pollington, *"On the range of fractional parts $\{\xi(p/q)^n\}$"*, Acta Arith. **70** (1995), 125-147.

## License

Released under the [MIT License](LICENSE).
