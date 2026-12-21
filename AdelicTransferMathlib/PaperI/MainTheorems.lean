import AdelicTransferMathlib.PaperI.LogAndPoisson
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# Paper I — Module 3: Main End-to-End Theorems (`MainTheorems`)

Complete unconditional end-to-end Mathlib proofs of Theorem 2 and Theorem 1 of Paper I:
1. `master_mahler_counting_bound`: Unified asymptotic counting theorem converting any
   disjoint good-block Fourier contraction `(mPre, dCore, r0, C1)` into
   `((ZSet p q X).ncard : ℝ) ≤ C * X ^ (log(p/q) / log q) * (log X) ^ (-δ)`.
2. `deltaPQ` and `deltaPQ_pos`: Explicit closed-form positive exponent for all coprime
   `2 ≤ q < p < q^2`.
3. `theorem_2_generalized_mahler_zpq`: Complete unconditional end-to-end Theorem 2 across
   the entire sharp Mahler regime `q ≥ 2`, `q < p < q^2`, `Nat.Coprime p q`.
4. `delta_m32_gt`: Rigorous pure-Mathlib (zero `native_decide`) certification of
   `(log(4/3) / log 2) * (-log(962219/1000000) / log(1 / (1 - log 2 / log 3))) > 0.016036`.
5. `theorem_1_mahler_3_2`: Complete unconditional end-to-end Theorem 1 for Mahler's `3/2`
   problem with explicit logarithmic saving exponent `-0.016036`.
-/

namespace AdelicTransferMathlib
namespace PaperI

open scoped BigOperators
open Complex Real Set Finset

/-! ## Section 1: Master Asymptotic Counting Bound (Step 6 Closure) -/

/-- Exact relation `1 - log(p/q) / log q = log(q^2 / p) / log q`. -/
lemma one_sub_alpha_eq {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) :
    1 - Real.log ((p : ℝ) / (q : ℝ)) / Real.log (q : ℝ) =
      Real.log ((q : ℝ) ^ 2 / (p : ℝ)) / Real.log (q : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have hppos : (0 : ℝ) < (p : ℝ) := cast_p_pos hq hqp
  have hlogq_ne : Real.log (q : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast (by omega : 1 < q)))
  rw [Real.log_div (ne_of_gt hppos) (ne_of_gt hqpos),
      Real.log_div (by positivity) (ne_of_gt hppos),
      Real.log_pow, Nat.cast_ofNat]
  field_simp [hlogq_ne]
  ring

lemma alpha_bounds {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2) :
    0 < Real.log ((p : ℝ) / (q : ℝ)) / Real.log (q : ℝ) ∧
    Real.log ((p : ℝ) / (q : ℝ)) / Real.log (q : ℝ) < 1 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hpq_gt1 : 1 < (p : ℝ) / (q : ℝ) := (one_lt_div hqpos).mpr (by exact_mod_cast hqp)
  have hpq_ltq : (p : ℝ) / (q : ℝ) < (q : ℝ) := by
    rw [div_lt_iff₀ hqpos]
    have : (p : ℝ) < (q : ℝ) ^ 2 := by exact_mod_cast hpq2
    linarith [sq (q : ℝ)]
  constructor
  · exact div_pos (Real.log_pos hpq_gt1) hlogq_pos
  · rw [div_lt_one hlogq_pos]
    exact Real.log_lt_log (by positivity) hpq_ltq

/-- Master asymptotic counting theorem: turns any good-block Fourier contraction into
the unconditional counting bound `|ZSet p q X| ≤ C * X^(log(p/q)/log q) * (log X)^(-δ)`. -/
theorem master_mahler_counting_bound {p q mPre dCore : ℕ}
    (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2) (hcop : Nat.Coprime p q)
    (hdCore : 1 ≤ dCore) {r0 C1 : ℝ} (hr0_pos : 0 < r0) (hr0_lt1 : r0 < 1) (hC1 : 1 ≤ C1)
    (hblocks : ∀ (k : ℕ) (r : ZMod (q ^ k)) (Q : ℕ) (js : Fin Q → ℕ),
      (∀ i : Fin Q, mPre ≤ js i ∧ js i + dCore ≤ k) →
      (∀ i : Fin Q, deltaStar p q ≤ distInt (thetaSeq p q k r (js i))) →
      (∀ (i : ℕ) (hi : i + 1 < Q), js ⟨i, by omega⟩ + (mPre + dCore) ≤ js ⟨i + 1, hi⟩) →
      ‖muHat p q k r‖ ≤ C1 * r0 ^ Q) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 < X0 ∧
      ∀ X : ℝ, X0 ≤ X →
        (ZSet p q X).Finite ∧
        ((ZSet p q X).ncard : ℝ) ≤
          C * X ^ (Real.log ((p : ℝ) / (q : ℝ)) / Real.log (q : ℝ)) *
          (Real.log X) ^ (-((Real.log ((q : ℝ) ^ 2 / (p : ℝ)) / Real.log (q : ℝ)) *
            c2_param p q r0)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have hppos : (0 : ℝ) < (p : ℝ) := cast_p_pos hq hqp
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hpmq_pos : (0 : ℝ) < (p : ℝ) - (q : ℝ) := by
    have : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
    linarith
  set α : ℝ := Real.log ((p : ℝ) / (q : ℝ)) / Real.log (q : ℝ)
  have hα := alpha_bounds hq hqp hpq2
  set c2 : ℝ := c2_param p q r0
  have hc2_pos : 0 < c2 := c2_param_pos hq hqp hpq2 hr0_pos hr0_lt1
  set δ : ℝ := (Real.log ((q : ℝ) ^ 2 / (p : ℝ)) / Real.log (q : ℝ)) * c2
  have hδ_eq : δ = (1 - α) * c2 := by rw [one_sub_alpha_eq hq hqp]
  have hδ_pos : 0 < δ := by rw [hδ_eq]; exact mul_pos (by linarith [hα.2]) hc2_pos
  set C0 : ℝ := C0_param p q mPre dCore
  have hC0_pos : 0 < C0 := C0_param_pos hq hqp hpq2 hdCore
  set C2 : ℝ := C1 / r0
  have hC2_pos : 0 < C2 := div_pos (by linarith) hr0_pos
  set C3 : ℝ := 2 * C2 * shellConst q C0 c2
  have hC3_pos : 0 < C3 := mul_pos (mul_pos (by norm_num) hC2_pos) (shellConst_pos hc2_pos)
  set C : ℝ :=
    ((2 * (p : ℝ) - (q : ℝ)) / ((p : ℝ) - (q : ℝ))) *
      (2 : ℝ) ^ α * (q : ℝ) ^ α * (4 * (q : ℝ) + C3) * (Real.log (q : ℝ)) ^ δ
  have hC_pos : 0 < C := by
    have h2pmq : 0 < 2 * (p : ℝ) - (q : ℝ) := by linarith
    have h1 : 0 < (2 * (p : ℝ) - (q : ℝ)) / ((p : ℝ) - (q : ℝ)) := div_pos h2pmq hpmq_pos
    have h2 : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
    have h3 : 0 < (q : ℝ) ^ α := Real.rpow_pos_of_pos hqpos α
    have h4 : 0 < 4 * (q : ℝ) + C3 := by positivity
    have h5 : 0 < (Real.log (q : ℝ)) ^ δ := Real.rpow_pos_of_pos hlogq_pos δ
    positivity
  set X0 : ℝ := max (Real.exp 1 + 1) (max ((q : ℝ) ^ ((2 * (q : ℝ)) ^ (1 / c2)) + 1) ((q : ℝ) + 1))
  have hX0_gt2 : 2 < X0 := by
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hle1 : Real.exp 1 + 1 ≤ X0 := le_max_left _ _
    linarith
  refine ⟨C, X0, hC_pos, hX0_gt2, ?_⟩
  intro X hX0X
  have hX_gt_e : Real.exp 1 < X := by
    have : Real.exp 1 + 1 ≤ X0 := le_max_left _ _
    linarith
  have hX_gt_q : (q : ℝ) < X := by
    have : (q : ℝ) + 1 ≤ X0 := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hX_ge_thr : (q : ℝ) ^ ((2 * (q : ℝ)) ^ (1 / c2)) ≤ X := by
    have : (q : ℝ) ^ ((2 * (q : ℝ)) ^ (1 / c2)) + 1 ≤ X0 :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  have hX_gt2 : 2 < X := lt_of_lt_of_le hX0_gt2 hX0X
  have hX_pos : 0 < X := by linarith
  have hlogX_gt1 : 1 < Real.log X := by
    have := Real.log_lt_log (Real.exp_pos 1) hX_gt_e
    rwa [Real.log_exp] at this
  have hlogX_pos : 0 < Real.log X := by linarith
  set L : ℝ := Real.log X / Real.log (q : ℝ)
  have hL_gt1 : 1 < L := by
    unfold L
    rw [one_lt_div hlogq_pos]
    exact Real.log_lt_log hqpos hX_gt_q
  have hL_pos : 0 < L := by linarith
  have hLc2_ge_2q : 2 * (q : ℝ) ≤ L ^ c2 := by
    have hlog_ge : (2 * (q : ℝ)) ^ (1 / c2) * Real.log (q : ℝ) ≤ Real.log X := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hqpos _) hX_ge_thr
      rwa [Real.log_rpow hqpos] at h1
    have hL_ge : (2 * (q : ℝ)) ^ (1 / c2) ≤ L := (le_div_iff₀ hlogq_pos).mpr hlog_ge
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hL_ge hc2_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hc2_pos), Real.rpow_one] at hpow
    exact hpow
  -- Choose N = ⌈X⌉₊ and k = ⌈log(N * L^c2) / log q⌉₊
  set N : ℕ := Nat.ceil X
  have hX_le_N : X ≤ (N : ℝ) := Nat.le_ceil X
  have hN_lt : (N : ℝ) < X + 1 := Nat.ceil_lt_add_one hX_pos.le
  have hN_le_2X : (N : ℝ) ≤ 2 * X := by linarith
  have hN_ge1 : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) := by linarith
    have : 1 < N := by exact_mod_cast this
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set k : ℕ := Nat.ceil (Real.log ((N : ℝ) * L ^ c2) / Real.log (q : ℝ))
  have hNL_gt_q : (q : ℝ) < (N : ℝ) * L ^ c2 := by
    calc (q : ℝ) < 2 * (q : ℝ) := by linarith
      _ ≤ L ^ c2 := hLc2_ge_2q
      _ = 1 * L ^ c2 := (one_mul _).symm
      _ ≤ (N : ℝ) * L ^ c2 := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hk_gt1_real : 1 < Real.log ((N : ℝ) * L ^ c2) / Real.log (q : ℝ) := by
    rw [one_lt_div hlogq_pos]
    exact Real.log_lt_log hqpos hNL_gt_q
  have hk_ge1 : 1 ≤ k := by
    have h1 : (1 : ℝ) < (k : ℝ) := lt_of_lt_of_le hk_gt1_real (Nat.le_ceil _)
    have h2 : 1 < k := by exact_mod_cast h1
    omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  -- Bounds on q^k and R = q^k / N
  set R : ℝ := ((q : ℝ) ^ k) / (N : ℝ)
  have hqk_ge : (N : ℝ) * L ^ c2 ≤ (q : ℝ) ^ k := by
    have h1 : Real.log ((N : ℝ) * L ^ c2) / Real.log (q : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
    have h2 : Real.log ((N : ℝ) * L ^ c2) ≤ (k : ℝ) * Real.log (q : ℝ) :=
      (div_le_iff₀ hlogq_pos).mp h1
    have h3 := Real.exp_le_exp.mpr h2
    rw [Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log hqpos] at h3
    exact h3
  have hqk_lt : (q : ℝ) ^ k < (q : ℝ) * ((N : ℝ) * L ^ c2) := by
    have h1 : (k : ℝ) < Real.log ((N : ℝ) * L ^ c2) / Real.log (q : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have h2 : (k : ℝ) * Real.log (q : ℝ) < Real.log ((N : ℝ) * L ^ c2) + Real.log (q : ℝ) := by
      have := mul_lt_mul_of_pos_right h1 hlogq_pos
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hlogq_pos), one_mul] at this
      exact this
    have h3 := Real.exp_lt_exp.mpr h2
    rw [Real.exp_nat_mul, Real.exp_log hqpos, Real.exp_add,
        Real.exp_log (by positivity), Real.exp_log hqpos, mul_comm _ (q : ℝ)] at h3
    exact h3
  have hR_ge_Lc2 : L ^ c2 ≤ R := (le_div_iff₀ hN_pos).mpr (by linarith)
  have hR_ge_2q : 2 * (q : ℝ) ≤ R := le_trans hLc2_ge_2q hR_ge_Lc2
  have hR_le_qLc2 : R ≤ (q : ℝ) * L ^ c2 := by
    rw [div_le_iff₀ hN_pos]; linarith
  have hR_pos : 0 < R := by linarith
  have hk_ge_L : L ≤ (k : ℝ) := by
    have hX_le_NL : X ≤ (N : ℝ) * L ^ c2 := by
      have h1 : (1 : ℝ) ≤ L ^ c2 := by linarith
      calc X ≤ (N : ℝ) := hX_le_N
        _ = (N : ℝ) * 1 := (mul_one _).symm
        _ ≤ (N : ℝ) * L ^ c2 := mul_le_mul_of_nonneg_left h1 hN_pos.le
    have hlog_le : Real.log X ≤ Real.log ((N : ℝ) * L ^ c2) := Real.log_le_log hX_pos hX_le_NL
    exact le_trans (div_le_div_of_nonneg_right hlog_le hlogq_pos.le) (Nat.le_ceil _)
  have hN_lt_qk : N < q ^ k := by
    have h1 : (N : ℝ) < (q : ℝ) ^ k := by
      have hle : 2 * (q : ℝ) * (N : ℝ) ≤ (q : ℝ) ^ k := by
        have := mul_le_mul_of_nonneg_right hR_ge_2q hN_pos.le
        rwa [div_mul_cancel₀ _ (ne_of_gt hN_pos)] at this
      have hlt : (N : ℝ) < 2 * (q : ℝ) * (N : ℝ) := by
        calc (N : ℝ) = 1 * (N : ℝ) := (one_mul _).symm
          _ < (2 * (q : ℝ)) * (N : ℝ) := mul_lt_mul_of_pos_right (by linarith) hN_pos
      exact lt_of_lt_of_le hlt hle
    have h2 : ((N : ℕ) : ℝ) < ((q ^ k : ℕ) : ℝ) := by simpa using h1
    exact_mod_cast h2
  -- Choose V0 = ⌊log(R / 2) / log q⌋₊
  set V0 : ℕ := Nat.floor (Real.log (R / 2) / Real.log (q : ℝ))
  have hR2_ge_q : (q : ℝ) ≤ R / 2 := by linarith
  have hlogR2_ge1 : 1 ≤ Real.log (R / 2) / Real.log (q : ℝ) :=
    (one_le_div hlogq_pos).mpr (Real.log_le_log hqpos hR2_ge_q)
  have hqV0_le_R2 : (q : ℝ) ^ V0 ≤ R / 2 := by
    have h1 : (V0 : ℝ) ≤ Real.log (R / 2) / Real.log (q : ℝ) := Nat.floor_le (by linarith)
    have h2 : (V0 : ℝ) * Real.log (q : ℝ) ≤ Real.log (R / 2) := (le_div_iff₀ hlogq_pos).mp h1
    have h3 := Real.exp_le_exp.mpr h2
    rw [Real.exp_nat_mul, Real.exp_log hqpos, Real.exp_log (by linarith)] at h3
    exact h3
  have hR2_lt_qV01 : R / 2 < (q : ℝ) * (q : ℝ) ^ V0 := by
    have h1 : Real.log (R / 2) / Real.log (q : ℝ) < (V0 : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : Real.log (R / 2) < ((V0 : ℝ) + 1) * Real.log (q : ℝ) := (div_lt_iff₀ hlogq_pos).mp h1
    have h3 := Real.exp_lt_exp.mpr h2
    rw [Real.exp_log (by linarith), ← Nat.cast_succ, Real.exp_nat_mul,
        Real.exp_log hqpos, pow_succ'] at h3
    exact h3
  have h2NqV0_le : 2 * N * q ^ V0 ≤ q ^ k := by
    have h1 : 2 * (N : ℝ) * (q : ℝ) ^ V0 ≤ (q : ℝ) ^ k := by
      have := mul_le_mul_of_nonneg_left hqV0_le_R2 (by positivity : 0 ≤ 2 * (N : ℝ))
      have hrw : 2 * (N : ℝ) * (R / 2) = (q : ℝ) ^ k := by
        simp only [R]; field_simp [ne_of_gt hN_pos]
      linarith
    have h2 : ((2 * N * q ^ V0 : ℕ) : ℝ) ≤ ((q ^ k : ℕ) : ℝ) := by simpa using h1
    exact_mod_cast h2
  have hV0_le_k : V0 ≤ k := by
    have hlt : q ^ V0 < q ^ k := by
      calc q ^ V0 = 1 * q ^ V0 := (one_mul _).symm
        _ < (2 * N) * q ^ V0 := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
        _ ≤ q ^ k := h2NqV0_le
    exact le_of_lt ((Nat.pow_lt_pow_iff_right (by omega : 1 < q)).mp hlt)
  have h2N_le_qkv : 2 * N ≤ q ^ (k - V0) := by
    have hpow : q ^ k = q ^ (k - V0) * q ^ V0 := by
      rw [← pow_add, Nat.sub_add_cancel hV0_le_k]
    rw [hpow] at h2NqV0_le
    exact Nat.le_of_mul_le_mul_right h2NqV0_le (Nat.pow_pos (by omega))
  -- Step A: Finiteness of ZSet p q X via injectivity of Nat.floor into Finset.range N
  have hfin : (ZSet p q X).Finite := by
    refine Set.Finite.of_finite_image (f := fun ξ : ℝ => Nat.floor ξ) ?_ ?_
    · refine (Finset.range N).finite_toSet.subset ?_
      rintro m ⟨ξ, hξ, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_range]
      have hlt : (Nat.floor ξ : ℝ) < (N : ℝ) :=
        lt_of_le_of_lt (Nat.floor_le hξ.2.1.le) (lt_of_lt_of_le hξ.1 hX_le_N)
      exact_mod_cast hlt
    · intro ξ₁ hξ₁ ξ₂ hξ₂ heq
      dsimp only at heq
      have h1 : (Nat.floor ξ₁ : ℤ) = Int.floor ξ₁ := Int.natCast_floor_eq_floor hξ₁.2.1.le
      have h2 : (Nat.floor ξ₂ : ℤ) = Int.floor ξ₂ := Int.natCast_floor_eq_floor hξ₂.2.1.le
      exact zNumber_unique_in_unit_interval hq hqp hpq2 hcop hξ₁.2 hξ₂.2 (by rw [← h1, ← h2, heq])
  refine ⟨hfin, ?_⟩
  -- Step B: Bound (ZSet p q X).ncard by ∑_{w ∈ SigmaZ p q k} fejerW q k N (psiZMod p q k w)
  have hinj_word : Set.InjOn (zWord p q k) (ZSet p q X) := by
    intro ξ₁ hξ₁ ξ₂ hξ₂ hw
    have hpsi1 := zNumber_psiZMod_eq (k := k) hq hqp hpq2 hcop hξ₁.2
    have hpsi2 := zNumber_psiZMod_eq (k := k) hq hqp hpq2 hcop hξ₂.2
    rw [hw] at hpsi1
    have hmod_eq : ((Int.floor ξ₁).toNat : ZMod (q ^ k)) = ((Int.floor ξ₂).toNat : ZMod (q ^ k)) :=
      hpsi1.trans hpsi2.symm
    have hlt1 : (Int.floor ξ₁).toNat < q ^ k := by
      have h1 : ((Int.floor ξ₁).toNat : ℤ) = Int.floor ξ₁ :=
        Int.toNat_of_nonneg (Int.floor_nonneg.mpr hξ₁.2.1.le)
      have h1R : ((Int.floor ξ₁).toNat : ℝ) < (N : ℝ) := by
        have hfl : (Int.floor ξ₁ : ℝ) ≤ ξ₁ := Int.floor_le ξ₁
        have hc : ((Int.floor ξ₁).toNat : ℝ) = (Int.floor ξ₁ : ℝ) := by exact_mod_cast h1
        linarith [hξ₁.1, hX_le_N]
      have hnat : (Int.floor ξ₁).toNat < N := by exact_mod_cast h1R
      omega
    have hlt2 : (Int.floor ξ₂).toNat < q ^ k := by
      have h2 : ((Int.floor ξ₂).toNat : ℤ) = Int.floor ξ₂ :=
        Int.toNat_of_nonneg (Int.floor_nonneg.mpr hξ₂.2.1.le)
      have h2R : ((Int.floor ξ₂).toNat : ℝ) < (N : ℝ) := by
        have hfl : (Int.floor ξ₂ : ℝ) ≤ ξ₂ := Int.floor_le ξ₂
        have hc : ((Int.floor ξ₂).toNat : ℝ) = (Int.floor ξ₂ : ℝ) := by exact_mod_cast h2
        linarith [hξ₂.1, hX_le_N]
      have hnat : (Int.floor ξ₂).toNat < N := by exact_mod_cast h2R
      omega
    have hval := congrArg ZMod.val hmod_eq
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
    have h1 : ((Int.floor ξ₁).toNat : ℤ) = Int.floor ξ₁ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr hξ₁.2.1.le)
    have h2 : ((Int.floor ξ₂).toNat : ℤ) = Int.floor ξ₂ :=
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr hξ₂.2.1.le)
    exact zNumber_unique_in_unit_interval hq hqp hpq2 hcop hξ₁.2 hξ₂.2 (by omega)
  have hncard_le_fejer : ((ZSet p q X).ncard : ℝ) ≤
      ∑ w ∈ SigmaZ p q k, fejerW q k N (psiZMod p q k w) := by
    let S_fin : Finset (List ℕ) := hfin.toFinset.image (zWord p q k)
    have hcard_eq : (ZSet p q X).ncard = S_fin.card := by
      rw [Set.ncard_eq_toFinset_card _ hfin]
      symm
      refine Finset.card_image_of_injOn ?_
      intro ξ₁ hξ₁ ξ₂ hξ₂ heq
      exact hinj_word (hfin.mem_toFinset.mp (Finset.mem_coe.mp hξ₁))
        (hfin.mem_toFinset.mp (Finset.mem_coe.mp hξ₂)) heq
    have hsub : S_fin ⊆ SigmaZ p q k := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨ξ, hξ, rfl⟩
      exact zWord_mem_SigmaZ hq hqp hpq2 hcop (hfin.mem_toFinset.mp hξ).2
    have hge1 : ∀ w ∈ S_fin, (1 : ℝ) ≤ fejerW q k N (psiZMod p q k w) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨ξ, hξ, rfl⟩
      have hξ' := hfin.mem_toFinset.mp hξ
      rw [← zNumber_psiZMod_eq hq hqp hpq2 hcop hξ'.2]
      have hm_le : (Int.floor ξ).toNat ≤ N := by
        have h1 : ((Int.floor ξ).toNat : ℤ) = Int.floor ξ :=
          Int.toNat_of_nonneg (Int.floor_nonneg.mpr hξ'.2.1.le)
        have h1R : ((Int.floor ξ).toNat : ℝ) ≤ (N : ℝ) := by
          have hc : ((Int.floor ξ).toNat : ℝ) = (Int.floor ξ : ℝ) := by exact_mod_cast h1
          linarith [Int.floor_le ξ, hξ'.1, hX_le_N]
        exact_mod_cast h1R
      exact fejerW_ge_one hN_ge1 hm_le
    rw [hcard_eq]
    calc (S_fin.card : ℝ)
        = ∑ _w ∈ S_fin, (1 : ℝ) := by simp
      _ ≤ ∑ w ∈ S_fin, fejerW q k N (psiZMod p q k w) := Finset.sum_le_sum hge1
      _ ≤ ∑ w ∈ SigmaZ p q k, fejerW q k N (psiZMod p q k w) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => fejerW_nonneg q k N _
  -- Step C: Apply Poisson counting bound + uniform Fourier decay
  have hpois := poisson_counting_bound (p := p) (q := q) (k := k) (N := N) (V0 := V0)
    (C0 := C0) (C2 := C2) (c2 := c2)
    hq hN_ge1 hk_ge1 hV0_le_k h2N_le_qkv hC0_pos hC2_pos.le hc2_pos
    (fun r hr => uniform_fourier_decay hq hqp hpq2 hcop hdCore hr0_pos hr0_lt1 hC1 hblocks hk_ge1 hr)
  -- Step D: Assemble asymptotic bound
  have hterm1 : 2 / ((q : ℝ) ^ V0) ≤ (4 * (q : ℝ)) / L ^ c2 := by
    have h1 : 2 / ((q : ℝ) ^ V0) ≤ 4 * (q : ℝ) / R := by
      rw [div_le_div_iff₀ (by positivity) hR_pos]
      linarith
    exact le_trans h1 (div_le_div_of_nonneg_left (by positivity) (by positivity) hR_ge_Lc2)
  have hterm2 : C3 / ((k : ℝ) ^ c2) ≤ C3 / L ^ c2 := by
    apply div_le_div_of_nonneg_left hC3_pos.le (Real.rpow_pos_of_pos hL_pos c2)
    exact Real.rpow_le_rpow hL_pos.le hk_ge_L hc2_pos.le
  have hbracket : 2 / ((q : ℝ) ^ V0) + C3 / ((k : ℝ) ^ c2) ≤ (4 * (q : ℝ) + C3) / L ^ c2 := by
    rw [add_div]; linarith
  have hcard_ub := (SigmaZ_card_bounds hq hqp hcop (k := k)).2
  have hpow_alpha : ((p : ℝ) / (q : ℝ)) ^ k = ((N : ℝ) * R) ^ α := by
    have hNR : (N : ℝ) * R = (q : ℝ) ^ k := by simp only [R]; field_simp [ne_of_gt hN_pos]
    rw [hNR, Real.rpow_def_of_pos (by positivity)]
    rw [Real.log_pow]
    have hsimp : (k : ℝ) * Real.log (q : ℝ) * α = (k : ℝ) * Real.log ((p : ℝ) / (q : ℝ)) := by
      simp only [α]; field_simp [ne_of_gt hlogq_pos]
    rw [hsimp, Real.exp_nat_mul, Real.exp_log (by positivity)]
  have hNR_alpha : ((N : ℝ) * R) ^ α ≤ (2 : ℝ) ^ α * X ^ α * ((q : ℝ) ^ α * (L ^ c2) ^ α) := by
    rw [Real.mul_rpow hN_pos.le hR_pos.le]
    have hN_pow : (N : ℝ) ^ α ≤ (2 : ℝ) ^ α * X ^ α := by
      calc (N : ℝ) ^ α ≤ (2 * X) ^ α := Real.rpow_le_rpow hN_pos.le hN_le_2X hα.1.le
        _ = (2 : ℝ) ^ α * X ^ α := Real.mul_rpow (by norm_num) hX_pos.le
    have hR_pow : R ^ α ≤ (q : ℝ) ^ α * (L ^ c2) ^ α := by
      calc R ^ α ≤ ((q : ℝ) * L ^ c2) ^ α := Real.rpow_le_rpow hR_pos.le hR_le_qLc2 hα.1.le
        _ = (q : ℝ) ^ α * (L ^ c2) ^ α := Real.mul_rpow hqpos.le (Real.rpow_nonneg hL_pos.le _)
    exact mul_le_mul hN_pow hR_pow (Real.rpow_nonneg hR_pos.le _) (by positivity)
  have hL_combine : (L ^ c2) ^ α / L ^ c2 = (Real.log (q : ℝ)) ^ δ * (Real.log X) ^ (-δ) := by
    rw [← Real.rpow_mul hL_pos.le, ← Real.rpow_sub hL_pos]
    have hexp : c2 * α - c2 = -δ := by rw [hδ_eq]; ring
    rw [hexp]
    unfold L
    rw [Real.div_rpow hlogX_pos.le hlogq_pos.le, Real.rpow_neg hlogq_pos.le, div_inv_eq_mul,
        mul_comm]
  have h2pmq_nn : 0 ≤ (2 * (p : ℝ) - (q : ℝ)) / ((p : ℝ) - (q : ℝ)) :=
    div_nonneg (by linarith) hpmq_pos.le
  calc ((ZSet p q X).ncard : ℝ)
      ≤ ∑ w ∈ SigmaZ p q k, fejerW q k N (psiZMod p q k w) := hncard_le_fejer
    _ ≤ ((SigmaZ p q k).card : ℝ) * (2 / ((q : ℝ) ^ V0) + C3 / ((k : ℝ) ^ c2)) := hpois
    _ ≤ (((2 * (p : ℝ) - (q : ℝ)) / ((p : ℝ) - (q : ℝ))) * ((p : ℝ) / (q : ℝ)) ^ k) *
          ((4 * (q : ℝ) + C3) / L ^ c2) := by
        exact mul_le_mul hcard_ub hbracket (by positivity) (by positivity)
    _ = ((2 * (p : ℝ) - (q : ℝ)) / ((p : ℝ) - (q : ℝ))) *
          ((N : ℝ) * R) ^ α * ((4 * (q : ℝ) + C3) / L ^ c2) := by
        rw [hpow_alpha]
    _ ≤ ((2 * (p : ℝ) - (q : ℝ)) / ((p : ℝ) - (q : ℝ))) *
          ((2 : ℝ) ^ α * X ^ α * ((q : ℝ) ^ α * (L ^ c2) ^ α)) *
          ((4 * (q : ℝ) + C3) / L ^ c2) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hNR_alpha h2pmq_nn) (by positivity)
    _ = ((2 * (p : ℝ) - (q : ℝ)) / ((p : ℝ) - (q : ℝ))) *
          (2 : ℝ) ^ α * (q : ℝ) ^ α * (4 * (q : ℝ) + C3) *
          ((L ^ c2) ^ α / L ^ c2) * X ^ α := by ring
    _ = C * X ^ α * (Real.log X) ^ (-δ) := by
        rw [hL_combine]; simp only [C]; ring

/-! ## Section 2: End-to-End Theorem 2 (All Coprime `q ≥ 2`, `q < p < q^2`) -/

/-- Explicit closed-form logarithmic saving exponent `δ(p, q) > 0` of Theorem 2. -/
noncomputable def deltaPQ (p q : ℕ) : ℝ :=
  (Real.log ((q : ℝ) ^ 2 / (p : ℝ)) / Real.log (q : ℝ)) *
    (-Real.log (1 - S_pq p q / 16) / Real.log (1 / rho p q))

theorem deltaPQ_pos (p q : ℕ) (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2)
    (hcop : Nat.Coprime p q) : 0 < deltaPQ p q := by
  have hS := S_pq_bounds hq hqp hpq2 hcop
  have hα := alpha_bounds hq hqp hpq2
  have hc2 := c2_param_pos hq hqp hpq2 (r0 := r0_pq p q)
    (by unfold r0_pq; linarith) (by unfold r0_pq; linarith)
  have h1mα : 0 < Real.log ((q : ℝ) ^ 2 / (p : ℝ)) / Real.log (q : ℝ) := by
    rw [← one_sub_alpha_eq hq hqp]; linarith [hα.2]
  exact mul_pos h1mα hc2

/-- **END-TO-END THEOREM 2 (Paper I)**:
Unconditional logarithmic improvement over Flatto (1992) across the entire sharp
generalized Mahler parameter regime `q ≥ 2`, `q < p < q^2`, `gcd(p, q) = 1`
(prime or composite `q`). -/
theorem theorem_2_generalized_mahler_zpq
    (p q : ℕ) (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2) (hcop : Nat.Coprime p q) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 < X0 ∧
      ∀ X : ℝ, X0 ≤ X →
        (ZSet p q X).Finite ∧
        ((ZSet p q X).ncard : ℝ) ≤
          C * X ^ (Real.log ((p : ℝ) / q) / Real.log q) *
          (Real.log X) ^ (-(deltaPQ p q)) := by
  have hS := S_pq_bounds hq hqp hpq2 hcop
  have hC1 := C1_pq_gt_one hq hqp hpq2 hcop
  exact master_mahler_counting_bound (p := p) (q := q) (mPre := m_pre p q) (dCore := d_core p q)
    hq hqp hpq2 hcop (d_core_pos p q)
    (r0 := r0_pq p q) (C1 := C1_pq p q)
    (by unfold r0_pq; linarith) (by unfold r0_pq; linarith) hC1.le
    (fun k r Q js hb hd hs => muHat_le_of_good_blocks_all_pq hq hqp hpq2 hcop r Q js hb hd hs)

/-! ## Section 3: End-to-End Theorem 1 (Classic Mahler `3/2` with Explicit `-0.016036`) -/

/-- Exact Mahler `3/2` `p_2`-skipping exponent `δ_{3/2}`. -/
noncomputable def delta_m32 : ℝ :=
  (Real.log ((4 : ℝ) / 3) / Real.log 2) *
    (-Real.log (962219 / 1000000 : ℝ) / Real.log (1 / rho 3 2))

/-- Rigorous pure-Mathlib lower bound `0.016036 < delta_m32` (ZERO `native_decide`). -/
theorem delta_m32_gt : (0.016036 : ℝ) < delta_m32 := by
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hlog3_lo : (1.0986122885 : ℝ) < Real.log 3 := Real.log_three_gt_d9
  have hlog3_hi : Real.log 3 < (1.0986122888 : ℝ) := Real.log_three_lt_d9
  have hexp1_lo : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlog3_pos : 0 < Real.log 3 := by linarith
  -- Bound 1: log(4/3) / log 2 > 0.415037497
  have hfac1 : (0.415037497 : ℝ) < Real.log ((4 : ℝ) / 3) / Real.log 2 := by
    have hlog43 : Real.log ((4 : ℝ) / 3) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_four_eq]
    rw [hlog43, lt_div_iff₀ hlog2_pos]
    nlinarith
  -- Bound 2: rho 3 2 > 0.369070244
  have hρ_lo : (0.369070244 : ℝ) < rho 3 2 := by
    unfold rho
    have hdiv_lt : Real.log 2 / Real.log 3 < (0.630929756 : ℝ) := by
      rw [div_lt_iff₀ hlog3_pos]
      nlinarith
    have hcast : Real.log ((2 : ℕ) : ℝ) / Real.log ((3 : ℕ) : ℝ) = Real.log 2 / Real.log 3 := by
      norm_num
    rw [hcast]
    linarith
  have hρ_pos : 0 < rho 3 2 := by linarith
  -- Bound 3: log(1 / rho 3 2) < 0.9967736 using log(y) = 1 + log(y / e) ≤ y / e
  have hlog_invρ_hi : Real.log (1 / rho 3 2) < (0.9967736 : ℝ) := by
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have h1 : Real.log (1 / rho 3 2) = 1 + Real.log (1 / (rho 3 2 * Real.exp 1)) := by
      have hrew : (1 : ℝ) / rho 3 2 = Real.exp 1 * (1 / (rho 3 2 * Real.exp 1)) := by
        field_simp [ne_of_gt hρ_pos, ne_of_gt he_pos]
      rw [hrew, Real.log_mul (ne_of_gt he_pos) (by positivity), Real.log_exp]
    have h2 : Real.log (1 / (rho 3 2 * Real.exp 1)) ≤ 1 / (rho 3 2 * Real.exp 1) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h3 : 1 / (rho 3 2 * Real.exp 1) < (0.9967736 : ℝ) := by
      rw [div_lt_iff₀ (mul_pos hρ_pos he_pos)]
      nlinarith
    linarith
  have hlog_invρ_pos : 0 < Real.log (1 / rho 3 2) := by
    have hρ := rho_bounds (p := 3) (q := 2) (by omega) (by omega) (by omega)
    exact Real.log_pos ((one_lt_div hρ.1).mpr (by linarith))
  -- Bound 4: -log(962219 / 1000000) > 0.038513 using Real.exp_bound' with n = 4
  have hneglog_lo : (0.038513 : ℝ) < -Real.log (962219 / 1000000 : ℝ) := by
    have hexp_ub : Real.exp (0.038513 : ℝ) < (1000000 / 962219 : ℝ) := by
      have hb := Real.exp_bound' (x := (0.038513 : ℝ)) (n := 4)
        (by norm_num) (by norm_num) (by omega)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hb
      norm_num [Nat.factorial] at hb
      linarith
    have hlog_lt : (0.038513 : ℝ) < Real.log (1000000 / 962219 : ℝ) := by
      rw [← Real.log_exp (0.038513 : ℝ)]
      exact Real.log_lt_log (Real.exp_pos _) hexp_ub
    have hlog_inv : -Real.log (962219 / 1000000 : ℝ) = Real.log (1000000 / 962219 : ℝ) := by
      rw [← Real.log_inv, inv_div]
    linarith
  -- Combine all bounds
  have hc2_lo : (0.0386376 : ℝ) < -Real.log (962219 / 1000000 : ℝ) / Real.log (1 / rho 3 2) := by
    rw [lt_div_iff₀ hlog_invρ_pos]
    nlinarith
  unfold delta_m32
  nlinarith

/-- **END-TO-END THEOREM 1 (Paper I — Classic Mahler `3/2` Problem)**:
Unconditionally, for all sufficiently large `X`,
`Z_{3/2}(X) ≤ C * X^(log(3/2) / log 2) * (log X)^(-0.016036)`. -/
theorem theorem_1_mahler_3_2 :
    ∃ C X0 : ℝ, 0 < C ∧ 2 < X0 ∧
      ∀ X : ℝ, X0 ≤ X →
        (ZSet 3 2 X).Finite ∧
        ((ZSet 3 2 X).ncard : ℝ) ≤
          C * X ^ (Real.log ((3 : ℝ) / 2) / Real.log 2) *
          (Real.log X) ^ (-(0.016036 : ℝ)) := by
  obtain ⟨C, X0, hC, hX0, hmain⟩ :=
    master_mahler_counting_bound (p := 3) (q := 2) (mPre := 18) (dCore := 3)
      (by omega) (by omega) (by omega) (by decide) (by omega)
      (r0 := 962219 / 1000000) (C1 := 20013)
      (by norm_num) (by norm_num) (by norm_num)
      (fun k r Q js hb hd hs => muHat_le_of_good_blocks_mahler32 r Q js hb hd hs)
  refine ⟨C, max X0 (Real.exp 1 + 1), hC, lt_of_lt_of_le hX0 (le_max_left _ _), ?_⟩
  intro X hX
  have hX_ge_X0 : X0 ≤ X := le_trans (le_max_left _ _) hX
  have hX_gt_e : Real.exp 1 < X := by
    have : Real.exp 1 + 1 ≤ X := le_trans (le_max_right _ _) hX
    linarith
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have := Real.log_lt_log (Real.exp_pos 1) hX_gt_e
    rw [Real.log_exp] at this
    exact le_of_lt this
  obtain ⟨hfin, hbound⟩ := hmain X hX_ge_X0
  refine ⟨hfin, ?_⟩
  have hdelta_eq :
      (Real.log (((2 : ℕ) : ℝ) ^ 2 / ((3 : ℕ) : ℝ)) / Real.log ((2 : ℕ) : ℝ)) *
        c2_param 3 2 (962219 / 1000000 : ℝ) = delta_m32 := by
    unfold delta_m32 c2_param
    norm_num
  have hbase_eq :
      Real.log (((3 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) / Real.log ((2 : ℕ) : ℝ) =
      Real.log ((3 : ℝ) / 2) / Real.log 2 := by norm_num
  rw [hdelta_eq, hbase_eq] at hbound
  have hrpow_mono : (Real.log X) ^ (-delta_m32) ≤ (Real.log X) ^ (-(0.016036 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hlogX_ge1 (neg_le_neg delta_m32_gt.le)
  have hX_pos : 0 < X := lt_trans (by norm_num) (lt_of_lt_of_le hX0 hX_ge_X0)
  have hpref_nn : 0 ≤ C * X ^ (Real.log ((3 : ℝ) / 2) / Real.log 2) :=
    mul_nonneg hC.le (Real.rpow_nonneg hX_pos.le _)
  exact le_trans hbound (mul_le_mul_of_nonneg_left hrpow_mono hpref_nn)

end PaperI
end AdelicTransferMathlib
