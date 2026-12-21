import AdelicTransfer.QRat

/-!
# Paper I: Generalized Mahler `Z_{p/q}` Perron–Foster–Lyapunov Core Theorems

Pure Lean 4 Core (`Init` only) formalization of the core theorems of Paper I:
1. `foster_lyapunov_drift_all_pq`: Universal Foster–Lyapunov drift bound for `(P_0 φ)(b)`.
2. `iterated_foster_lyapunov`: Iterated affine contraction and uniform neutral-block bound.
3. `equal_weight_diamond_all_pq`: Exact equal-weight core diamond identity for all `q < p < 2q` and `s : Nat`.
4. `universal_contraction_all_pq`: Closed-form universal contraction `1 - S/16` across Region 1
   and Region 2, including Region 1 monotonicity and the Möbius endpoint-maximum lemma.
5. `mahler32_p2_skip_certificate`: Exact Perron–Markov return-probability certificate `p_n ≥ 3328/6561`
   for `3 ≤ n ≤ 17`, rational square-root certificate `800000000000 < 894441^2`, and
   exact Mahler `3/2` contraction `r_0 ≤ 962219/1000000`.
6. `near_zero_run_bound_all_pq`: Near-zero run propagation and exact integer length bound
   `p^(t_1 - t_0) < q^t_1` for all `2 ≤ q < p`, plus the coprime non-divisibility lower bound.
-/

namespace AdelicTransfer
namespace PaperI

open QRat

/-! ## Section 1: Universal Foster–Lyapunov Drift for All `2 ≤ q < p` -/

/-- Perron-normalized transfer step `(P_0 φ)(b)` for `φ(b) = 1/b`. -/
def P0_phi (p q m : Nat) (b : QRat) : QRat :=
  (QRat.ofNat m / (QRat.ofNat p * b)) * QRat.ofNat q +
  ((QRat.ofNat p * b - QRat.ofNat m) / (QRat.ofNat p * b)) *
    (QRat.ofNat q / (QRat.ofNat p * b - QRat.ofNat m))

/--
**Theorem (`foster_lyapunov_drift_all_pq`)**:
For ALL `2 ≤ q < p`, ALL `b : QRat` with `0 < b ≤ 1/q`, and ALL `m : Nat` with
`m < p * b ≤ m + 1`, the Perron-normalized step `(P_0 φ)(b)` satisfies
`(P_0 φ)(b) ≤ (q / p) * (1 / b) + q` (and equals `(q/p)*(1/b) + (m/(p*b))*q`).
-/
theorem foster_lyapunov_drift_all_pq (p q m : Nat) (hq : 2 ≤ q) (hpq : q < p)
    (b : QRat) (hb_pos : (0 : QRat) < b) (_hb_le : b ≤ 1 / QRat.ofNat q)
    (hm_lo : QRat.ofNat m < QRat.ofNat p * b)
    (_hm_hi : QRat.ofNat p * b ≤ QRat.ofNat (m + 1)) :
    P0_phi p q m b ≤ (QRat.ofNat q / QRat.ofNat p) * (1 / b) + QRat.ofNat q := by
  unfold P0_phi
  have hp_pos : (0 : QRat) < QRat.ofNat p := ofNat_pos (by omega)
  have hq_pos : (0 : QRat) < QRat.ofNat q := ofNat_pos (by omega)
  have hpb_pos : (0 : QRat) < QRat.ofNat p * b := mul_pos hp_pos hb_pos
  have hrem_pos : (0 : QRat) < QRat.ofNat p * b - QRat.ofNat m := sub_pos_iff.mpr hm_lo
  -- Term 1: (m / (p * b)) * q ≤ 1 * q = q
  have hterm1 : (QRat.ofNat m / (QRat.ofNat p * b)) * QRat.ofNat q ≤ QRat.ofNat q := by
    have hfrac : QRat.ofNat m / (QRat.ofNat p * b) ≤ 1 := by
      rw [div_le_iff hpb_pos]
      exact le_of_lt (lt_of_lt_of_le hm_lo (le_of_eqv (eqv_symm (one_mul _))))
    exact le_trans (mul_le_mul_of_nonneg_right hfrac (le_of_lt hq_pos)) (le_of_eqv (one_mul _))
  -- Term 2: ((p*b - m) / (p*b)) * (q / (p*b - m)) ≈ (q / p) * (1 / b)
  have hterm2 :
      ((QRat.ofNat p * b - QRat.ofNat m) / (QRat.ofNat p * b)) *
        (QRat.ofNat q / (QRat.ofNat p * b - QRat.ofNat m)) ≈
      (QRat.ofNat q / QRat.ofNat p) * (1 / b) := by
    have h1 := div_mul_div_pos hpb_pos hrem_pos
      (a := QRat.ofNat p * b - QRat.ofNat m) (c := QRat.ofNat q)
    have h2 := div_mul_div_pos hp_pos hb_pos (a := QRat.ofNat q) (c := (1 : QRat))
    have hdenom_pos : (0 : QRat) < (QRat.ofNat p * b) * (QRat.ofNat p * b - QRat.ofNat m) :=
      mul_pos hpb_pos hrem_pos
    have h3 :
        ((QRat.ofNat p * b - QRat.ofNat m) * QRat.ofNat q) /
          ((QRat.ofNat p * b) * (QRat.ofNat p * b - QRat.ofNat m)) ≈
        (QRat.ofNat q * 1) / (QRat.ofNat p * b) := by
      unfold eqv
      rw [div_pos_num hdenom_pos, div_pos_den hdenom_pos, div_pos_num hpb_pos, div_pos_den hpb_pos]
      simp only [sub_num, sub_den, mul_num, mul_den, ofNat_num, ofNat_den,
                 Int.natCast_mul]
      dsimp only [OfNat.ofNat, QRat.ofNat]
      grind
    exact eqv_trans h1 (eqv_trans h3 (eqv_symm h2))
  have hsum :
      (QRat.ofNat m / (QRat.ofNat p * b)) * QRat.ofNat q +
        ((QRat.ofNat p * b - QRat.ofNat m) / (QRat.ofNat p * b)) *
          (QRat.ofNat q / (QRat.ofNat p * b - QRat.ofNat m)) ≤
      QRat.ofNat q + (QRat.ofNat q / QRat.ofNat p) * (1 / b) :=
    add_le_add hterm1 (le_of_eqv hterm2)
  exact le_trans hsum (le_of_eqv (add_comm _ _))

/-! ## Section 2: Iterated Foster–Lyapunov & Uniform Neutral Block Bound -/

theorem uniform_neutral_block_bound (r K u β : QRat) (n : Nat)
    (hr0 : (0 : QRat) ≤ r) (hr1 : r ≤ 1) (hK : (0 : QRat) ≤ K)
    (hu : (0 : QRat) ≤ u) (hβ : (0 : QRat) < β) :
    1 + β * (r ^ n * u + K * (1 - r ^ n)) ≤ (1 + K * β) * (1 + β * u) := by
  have hrn0 : (0 : QRat) ≤ r ^ n := pow_nonneg hr0 n
  have hrn1 : r ^ n ≤ 1 := pow_le_one hr0 hr1 n
  have h1mrn : (0 : QRat) ≤ 1 - r ^ n := sub_nonneg_iff.mpr hrn1
  have hβ0 : (0 : QRat) ≤ β := le_of_lt hβ
  have hdiff_nonneg :
      (0 : QRat) ≤ β * u * (1 - r ^ n) + (K * β * r ^ n + K * β * β * u) :=
    add_nonneg (mul_nonneg (mul_nonneg hβ0 hu) h1mrn)
      (add_nonneg (mul_nonneg (mul_nonneg hK hβ0) hrn0)
        (mul_nonneg (mul_nonneg (mul_nonneg hK hβ0) hβ0) hu))
  rw [← sub_nonneg_iff]
  have hid :
      (1 + K * β) * (1 + β * u) - (1 + β * (r ^ n * u + K * (1 - r ^ n))) ≈
      β * u * (1 - r ^ n) + (K * β * r ^ n + K * β * β * u) := by
    generalize r ^ n = rn
    qrat_ring
  exact (eqv_le_iff (eqv_refl 0) (eqv_symm hid)).mp hdiff_nonneg

/--
**Theorem (`iterated_foster_lyapunov`)**:
For ALL `x : Nat → QRat`, `r c : QRat` with `0 ≤ r < 1` and `0 ≤ c` satisfying
`∀ k, x (k + 1) ≤ r * x k + c`:
1. For ALL `n : Nat`: `x n ≤ r ^ n * x 0 + (c / (1 - r)) * (1 - r ^ n)`.
2. Setting `K = c / (1 - r)`, for ALL `n : Nat`, `0 ≤ u`, `0 < β`:
   `1 + β * (r ^ n * u + K * (1 - r ^ n)) ≤ (1 + K * β) * (1 + β * u)`.
-/
theorem iterated_foster_lyapunov (x : Nat → QRat) (r c : QRat)
    (hr0 : (0 : QRat) ≤ r) (hr1 : r < 1) (hc0 : (0 : QRat) ≤ c)
    (hstep : ∀ k : Nat, x (k + 1) ≤ r * x k + c) :
    (∀ n : Nat, x n ≤ r ^ n * x 0 + (c / (1 - r)) * (1 - r ^ n)) ∧
    (∀ (n : Nat) (u β : QRat), (0 : QRat) ≤ u → (0 : QRat) < β →
      1 + β * (r ^ n * u + (c / (1 - r)) * (1 - r ^ n)) ≤
        (1 + (c / (1 - r)) * β) * (1 + β * u)) := by
  have h1mr_pos : (0 : QRat) < 1 - r := sub_pos_iff.mpr hr1
  have h1mr_ne : ¬ ((1 - r) ≈ 0) := by
    rw [eqv_zero_iff]; rw [zero_lt_iff] at h1mr_pos; omega
  constructor
  · intro n
    induction n with
    | zero =>
      have h0 : r ^ 0 * x 0 + (c / (1 - r)) * (1 - r ^ 0) ≈ x 0 := by
        have hpow : r ^ 0 ≈ 1 := pow_zero r
        have h1 : r ^ 0 * x 0 ≈ x 0 := eqv_trans (mul_congr hpow (eqv_refl _)) (one_mul _)
        have h2 : QRat.eqv ((1 : QRat) - r ^ 0) 0 := eqv_trans (sub_congr (eqv_refl 1) hpow) (sub_self 1)
        have h3 : QRat.eqv ((c / (1 - r)) * ((1 : QRat) - r ^ 0)) 0 :=
          eqv_trans (mul_congr (eqv_refl _) h2) (mul_zero _)
        exact eqv_trans (add_congr h1 h3) (add_zero _)
      exact le_of_eqv (eqv_symm h0)
    | succ k ih =>
      have h1 : x (k + 1) ≤ r * x k + c := hstep k
      have h2 : r * x k + c ≤ r * (r ^ k * x 0 + (c / (1 - r)) * (1 - r ^ k)) + c :=
        add_le_add_right (mul_le_mul_of_nonneg_left ih hr0) c
      have hc_rew : c ≈ (c / (1 - r)) * (1 - r) := eqv_symm (div_mul_cancel h1mr_ne)
      have h3 :
          r * (r ^ k * x 0 + (c / (1 - r)) * (1 - r ^ k)) + c ≈
          r ^ (k + 1) * x 0 + (c / (1 - r)) * (1 - r ^ (k + 1)) := by
        have hp : r ^ (k + 1) ≈ r ^ k * r := pow_succ r k
        have ha :
            r * (r ^ k * x 0 + (c / (1 - r)) * (1 - r ^ k)) + c ≈
            r * (r ^ k * x 0 + (c / (1 - r)) * (1 - r ^ k)) + (c / (1 - r)) * (1 - r) :=
          add_congr (eqv_refl _) hc_rew
        have hb :
            r * (r ^ k * x 0 + (c / (1 - r)) * (1 - r ^ k)) + (c / (1 - r)) * (1 - r) ≈
            (r ^ k * r) * x 0 + (c / (1 - r)) * (1 - r ^ k * r) := by
          generalize r ^ k = rk, c / (1 - r) = K
          qrat_ring
        have hfin :
            (r ^ k * r) * x 0 + (c / (1 - r)) * (1 - r ^ k * r) ≈
            r ^ (k + 1) * x 0 + (c / (1 - r)) * (1 - r ^ (k + 1)) :=
          add_congr (mul_congr (eqv_symm hp) (eqv_refl _))
            (mul_congr (eqv_refl _) (sub_congr (eqv_refl 1) (eqv_symm hp)))
        exact eqv_trans ha (eqv_trans hb hfin)
      exact le_trans h1 (le_trans h2 (le_of_eqv h3))
  · intro n u β hu hβ
    have hK0 : (0 : QRat) ≤ c / (1 - r) := div_nonneg_of_nonneg_pos hc0 h1mr_pos
    exact uniform_neutral_block_bound r (c / (1 - r)) u β n hr0 (le_of_lt hr1) hK0 hu hβ

/-! ## Section 3: Equal-Weight Core Diamond for All `q < p < 2q` and All `s : Nat` -/

/--
**Theorem (`equal_weight_diamond_all_pq`)**:
For ALL `0 < q < p < 2 * q` and ALL `s : Nat`, the multi-step return path `1 0^{s+1}` from `1/q`
has exact Perron weight `((p - q) / p) / (p * (p / q)^s * ((p - q) / q^2)) ≈ (q / p)^(s + 2)`,
matching the constant path `0^{s+2}` identically.
-/
theorem equal_weight_diamond_all_pq (p q s : Nat) (hq : 0 < q) (hpq : q < p) (_hp2q : p < 2 * q) :
    ((QRat.ofNat p - QRat.ofNat q) / QRat.ofNat p) /
      (QRat.ofNat p * (QRat.ofNat p / QRat.ofNat q) ^ s *
        ((QRat.ofNat p - QRat.ofNat q) / (QRat.ofNat q ^ 2))) ≈
    (QRat.ofNat q / QRat.ofNat p) ^ (s + 2) := by
  have hq_pos : (0 : QRat) < QRat.ofNat q := ofNat_pos hq
  have hp_pos : (0 : QRat) < QRat.ofNat p := ofNat_pos (by omega)
  have hpmq_pos : (0 : QRat) < QRat.ofNat p - QRat.ofNat q :=
    sub_pos_iff.mpr (ofNat_lt_ofNat hpq)
  have hpq_pos : (0 : QRat) < QRat.ofNat p / QRat.ofNat q := div_pos_of_pos hp_pos hq_pos
  have hq2_pos : (0 : QRat) < QRat.ofNat q ^ 2 := pow_pos hq_pos 2
  have hb1_pos : (0 : QRat) < (QRat.ofNat p - QRat.ofNat q) / (QRat.ofNat q ^ 2) :=
    div_pos_of_pos hpmq_pos hq2_pos
  have hps_pos : (0 : QRat) < QRat.ofNat p ^ s := pow_pos hp_pos s
  have hqs_pos : (0 : QRat) < QRat.ofNat q ^ s := pow_pos hq_pos s
  -- Simplify (p / q)^s ≈ p^s / q^s
  have hpow_pq : (QRat.ofNat p / QRat.ofNat q) ^ s ≈ QRat.ofNat p ^ s / QRat.ofNat q ^ s :=
    div_pow_pos hq_pos s
  -- Simplify denominator: p * (p^s / q^s) * ((p - q) / q^2) ≈ (p^(s+1) * (p - q)) / q^(s+2)
  have hden_eqv :
      QRat.ofNat p * (QRat.ofNat p / QRat.ofNat q) ^ s *
        ((QRat.ofNat p - QRat.ofNat q) / (QRat.ofNat q ^ 2)) ≈
      (QRat.ofNat p ^ (s + 1) * (QRat.ofNat p - QRat.ofNat q)) / (QRat.ofNat q ^ (s + 2)) := by
    have h1 :
        QRat.ofNat p * (QRat.ofNat p / QRat.ofNat q) ^ s ≈
        (QRat.ofNat p ^ (s + 1)) / (QRat.ofNat q ^ s) := by
      have ha : QRat.ofNat p * (QRat.ofNat p / QRat.ofNat q) ^ s ≈
                QRat.ofNat p * (QRat.ofNat p ^ s / QRat.ofNat q ^ s) :=
        mul_congr (eqv_refl _) hpow_pq
      have hb : QRat.ofNat p * (QRat.ofNat p ^ s / QRat.ofNat q ^ s) ≈
                (QRat.ofNat p * QRat.ofNat p ^ s) / (QRat.ofNat q ^ s) :=
        mul_div_assoc _ _ _
      have hc : QRat.ofNat p * QRat.ofNat p ^ s ≈ QRat.ofNat p ^ (s + 1) :=
        eqv_trans (mul_comm _ _) (eqv_symm (pow_succ _ s))
      exact eqv_trans ha (eqv_trans hb (div_congr hc (eqv_refl _) hqs_pos))
    have h2 :
        (QRat.ofNat p ^ (s + 1) / QRat.ofNat q ^ s) *
          ((QRat.ofNat p - QRat.ofNat q) / QRat.ofNat q ^ 2) ≈
        (QRat.ofNat p ^ (s + 1) * (QRat.ofNat p - QRat.ofNat q)) /
          (QRat.ofNat q ^ s * QRat.ofNat q ^ 2) :=
      div_mul_div_pos hqs_pos hq2_pos
    have h3 : QRat.ofNat q ^ s * QRat.ofNat q ^ 2 ≈ QRat.ofNat q ^ (s + 2) :=
      eqv_symm (pow_add _ s 2)
    exact eqv_trans (mul_congr h1 (eqv_refl _))
      (eqv_trans h2 (div_congr (eqv_refl _) h3 (mul_pos hqs_pos hq2_pos)))
  have hden_pos :
      (0 : QRat) < QRat.ofNat p * (QRat.ofNat p / QRat.ofNat q) ^ s *
        ((QRat.ofNat p - QRat.ofNat q) / (QRat.ofNat q ^ 2)) :=
    mul_pos (mul_pos hp_pos (pow_pos hpq_pos s)) hb1_pos
  have hnum_den_pos : (0 : QRat) < QRat.ofNat p ^ (s + 1) * (QRat.ofNat p - QRat.ofNat q) :=
    mul_pos (pow_pos hp_pos (s + 1)) hpmq_pos
  have hqs2_pos : (0 : QRat) < QRat.ofNat q ^ (s + 2) := pow_pos hq_pos (s + 2)
  have hps2_pos : (0 : QRat) < QRat.ofNat p ^ (s + 2) := pow_pos hp_pos (s + 2)
  -- Divide: ((p - q) / p) / ((p^(s+1) * (p - q)) / q^(s+2)) ≈ q^(s+2) / p^(s+2)
  have hdiv1 :
      ((QRat.ofNat p - QRat.ofNat q) / QRat.ofNat p) /
        (QRat.ofNat p * (QRat.ofNat p / QRat.ofNat q) ^ s *
          ((QRat.ofNat p - QRat.ofNat q) / (QRat.ofNat q ^ 2))) ≈
      ((QRat.ofNat p - QRat.ofNat q) / QRat.ofNat p) /
        ((QRat.ofNat p ^ (s + 1) * (QRat.ofNat p - QRat.ofNat q)) / QRat.ofNat q ^ (s + 2)) :=
    div_congr (eqv_refl _) hden_eqv hden_pos
  have hdiv2 :
      ((QRat.ofNat p - QRat.ofNat q) / QRat.ofNat p) /
        ((QRat.ofNat p ^ (s + 1) * (QRat.ofNat p - QRat.ofNat q)) / QRat.ofNat q ^ (s + 2)) ≈
      (((QRat.ofNat p - QRat.ofNat q) / QRat.ofNat p) * QRat.ofNat q ^ (s + 2)) /
        (QRat.ofNat p ^ (s + 1) * (QRat.ofNat p - QRat.ofNat q)) :=
    div_div_pos hnum_den_pos hqs2_pos
  have hdiv3 :
      (((QRat.ofNat p - QRat.ofNat q) / QRat.ofNat p) * QRat.ofNat q ^ (s + 2)) /
        (QRat.ofNat p ^ (s + 1) * (QRat.ofNat p - QRat.ofNat q)) ≈
      (QRat.ofNat q ^ (s + 2)) / (QRat.ofNat p ^ (s + 2)) := by
    have hps2 : QRat.ofNat p ^ (s + 2) ≈ QRat.ofNat p ^ (s + 1) * QRat.ofNat p :=
      pow_succ (QRat.ofNat p) (s + 1)
    have htmp :
        ((QRat.ofNat p - QRat.ofNat q) / QRat.ofNat p) * QRat.ofNat q ^ (s + 2) ≈
        ((QRat.ofNat p - QRat.ofNat q) * QRat.ofNat q ^ (s + 2)) / QRat.ofNat p :=
      eqv_trans (mul_comm _ _) (eqv_trans (mul_div_assoc _ _ _) (div_congr (mul_comm _ _) (eqv_refl _) hp_pos))
    have hstep1 := div_congr htmp (eqv_refl _) hnum_den_pos
    have hstep2 :
        (((QRat.ofNat p - QRat.ofNat q) * QRat.ofNat q ^ (s + 2)) / QRat.ofNat p) /
          (QRat.ofNat p ^ (s + 1) * (QRat.ofNat p - QRat.ofNat q)) ≈
        (QRat.ofNat q ^ (s + 2)) / (QRat.ofNat p ^ (s + 2)) := by
      have hrhs_rew := div_congr (eqv_refl (QRat.ofNat q ^ (s + 2))) hps2 hps2_pos
      refine eqv_trans ?_ (eqv_symm hrhs_rew)
      have hpp_pos : (0 : QRat) < QRat.ofNat p ^ (s + 1) * QRat.ofNat p :=
        mul_pos (pow_pos hp_pos (s + 1)) hp_pos
      unfold eqv
      rw [div_pos_num hnum_den_pos, div_pos_den hnum_den_pos,
          div_pos_num hp_pos, div_pos_den hp_pos,
          div_pos_num hpp_pos, div_pos_den hpp_pos]
      simp only [mul_num, mul_den, sub_num, sub_den, ofNat_num, ofNat_den, Int.natCast_mul]
      grind
    exact eqv_trans hstep1 hstep2
  have hdiv4 : (QRat.ofNat q ^ (s + 2)) / (QRat.ofNat p ^ (s + 2)) ≈
               (QRat.ofNat q / QRat.ofNat p) ^ (s + 2) :=
    eqv_symm (div_pow_pos hp_pos (s + 2))
  exact eqv_trans hdiv1 (eqv_trans hdiv2 (eqv_trans hdiv3 hdiv4))

/-! ## Section 4: Universal Contraction `1 - S/16` Across Regions 1 & 2 -/

def R1 (K c β u : QRat) : QRat :=
  (1 + β * (c * u + K * (1 - c))) / (1 + β * u)

def R2 (K q_rat c S β u : QRat) : QRat :=
  ((1 - S) + β * (c * u + K * (1 - c) - q_rat * S)) / (1 + β * u)

/--
**Möbius endpoint-maximum lemma**:
For any linear-fractional function `f(u) = (A + B * u) / (1 + β * u)` with positive denominator
on `[u_lo, u_hi]`, `f(u) ≤ max (f u_lo) (f u_hi)` for every `u ∈ [u_lo, u_hi]`.
-/
theorem mobius_endpoint_max (A B β u_lo u_hi u : QRat)
    (hlo : u_lo ≤ u) (hhi : u ≤ u_hi)
    (hd_lo : (0 : QRat) < 1 + β * u_lo)
    (hd_u : (0 : QRat) < 1 + β * u)
    (hd_hi : (0 : QRat) < 1 + β * u_hi) :
    (A + B * u) / (1 + β * u) ≤
      QRat.max ((A + B * u_lo) / (1 + β * u_lo)) ((A + B * u_hi) / (1 + β * u_hi)) := by
  have hcross : ∀ x y : QRat,
      (A + B * y) * (1 + β * x) - (A + B * x) * (1 + β * y) ≈ (B - A * β) * (y - x) := by
    intro x y; qrat_ring
  rcases le_total (B - A * β) 0 with hdec | hinc
  · -- Decreasing: f(u) ≤ f(u_lo) ≤ max
    have hle : (A + B * u) / (1 + β * u) ≤ (A + B * u_lo) / (1 + β * u_lo) := by
      rw [div_le_div_iff hd_u hd_lo, ← sub_nonneg_iff]
      have h1 : (A + B * u_lo) * (1 + β * u) - (A + B * u) * (1 + β * u_lo) ≈
                (-(B - A * β)) * (u - u_lo) := by qrat_ring
      have hpos1 : (0 : QRat) ≤ -(B - A * β) := by
        have := neg_le_neg hdec
        exact le_trans (le_of_eqv (by decide : (0 : QRat) ≈ -0)) this
      have hpos2 : (0 : QRat) ≤ u - u_lo := sub_nonneg_iff.mpr hlo
      exact (eqv_le_iff (eqv_refl 0) (eqv_symm h1)).mp (mul_nonneg hpos1 hpos2)
    exact le_trans hle (le_max_left _ _)
  · -- Increasing: f(u) ≤ f(u_hi) ≤ max
    have hle : (A + B * u) / (1 + β * u) ≤ (A + B * u_hi) / (1 + β * u_hi) := by
      rw [div_le_div_iff hd_u hd_hi, ← sub_nonneg_iff]
      have hpos2 : (0 : QRat) ≤ u_hi - u := sub_nonneg_iff.mpr hhi
      exact (eqv_le_iff (eqv_refl 0) (eqv_symm (hcross u u_hi))).mp (mul_nonneg hinc hpos2)
    exact le_trans hle (le_max_right _ _)

private theorem mul_div_cancel_left_pos {a x : QRat} (ha : (0 : QRat) < a) :
    (a * x) / a ≈ x := by
  unfold eqv
  rw [div_pos_num ha, div_pos_den ha]
  simp only [mul_num, mul_den, Int.natCast_mul]
  grind

private theorem mul_max_le {c x y z : QRat} (hx : c * x ≤ z) (hy : c * y ≤ z) :
    c * QRat.max x y ≤ z := by
  unfold QRat.max
  split
  · exact hy
  · exact hx

/-- Region 1 monotonicity: for `c ≤ 1`, `K ≥ 0`, `β > 0`, `u ≥ u_star ≥ 0`, `R1(u) ≤ R1(u_star)`. -/
theorem R1_antitone (K c β u_star u : QRat)
    (hK : (0 : QRat) ≤ K) (hc : c ≤ 1) (hβ : (0 : QRat) < β)
    (hus : (0 : QRat) ≤ u_star) (hu : u_star ≤ u) :
    R1 K c β u ≤ R1 K c β u_star := by
  unfold R1
  have hdu : (0 : QRat) < 1 + β * u :=
    add_pos_of_pos_of_nonneg (by decide) (mul_nonneg (le_of_lt hβ) (le_trans hus hu))
  have hdus : (0 : QRat) < 1 + β * u_star :=
    add_pos_of_pos_of_nonneg (by decide) (mul_nonneg (le_of_lt hβ) hus)
  rw [div_le_div_iff hdu hdus, ← sub_nonneg_iff]
  have hid :
      (1 + β * (c * u_star + K * (1 - c))) * (1 + β * u) -
        (1 + β * (c * u + K * (1 - c))) * (1 + β * u_star) ≈
      β * (1 - c) * (1 + β * K) * (u - u_star) := by qrat_ring
  have hpos : (0 : QRat) ≤ β * (1 - c) * (1 + β * K) * (u - u_star) :=
    mul_nonneg
      (mul_nonneg (mul_nonneg (le_of_lt hβ) (sub_nonneg_iff.mpr hc))
        (le_of_lt (add_pos_of_pos_of_nonneg (by decide) (mul_nonneg (le_of_lt hβ) hK))))
      (sub_nonneg_iff.mpr hu)
  exact (eqv_le_iff (eqv_refl 0) (eqv_symm hid)).mp hpos

/--
**Theorem (`universal_contraction_all_pq`)**:
For ALL rational parameters `K, u_star, q_rat, c, S, β` satisfying the Paper I conditions
(`0 < q_rat ≤ K`, `4 * K ≤ u_star`, `0 ≤ c ≤ 1/4`, `0 < S < 2/5`, `β ≈ S / (4 * K)`):
1. Region 1 at `u_star`: `(1 + K * β) * R1 K c β u_star ≤ 1 - S / 16`.
2. Region 1 monotonicity for all `u ≥ u_star`: `R1 K c β u ≤ R1 K c β u_star` (hence `(1 + K * β) * R1 ≤ 1 - S / 16`).
3. Region 2 at both endpoints `u = q_rat` and `u = u_star`:
   `(1 + K * β) * R2 K q_rat c S β q_rat ≤ 1 - S / 16` and
   `(1 + K * β) * R2 K q_rat c S β u_star ≤ 1 - S / 16`.
4. Full Region 2 bound via the Möbius endpoint-maximum lemma:
   for ALL `u ∈ [q_rat, u_star]`, `(1 + K * β) * R2 K q_rat c S β u ≤ 1 - S / 16`.
-/
theorem universal_contraction_all_pq (K u_star q_rat c S β : QRat)
    (hq_pos : (0 : QRat) < q_rat) (hqK : q_rat ≤ K)
    (hu_star : 4 * K ≤ u_star)
    (hc0 : (0 : QRat) ≤ c) (hc14 : c ≤ 1 / 4)
    (hS0 : (0 : QRat) < S) (hS25 : S < 2 / 5)
    (hβ_def : β ≈ S / (4 * K)) :
    ((1 + K * β) * R1 K c β u_star ≤ 1 - S / 16) ∧
    (∀ u : QRat, u_star ≤ u → R1 K c β u ≤ R1 K c β u_star) ∧
    ((1 + K * β) * R2 K q_rat c S β q_rat ≤ 1 - S / 16) ∧
    ((1 + K * β) * R2 K q_rat c S β u_star ≤ 1 - S / 16) ∧
    (∀ u : QRat, q_rat ≤ u → u ≤ u_star → (1 + K * β) * R2 K q_rat c S β u ≤ 1 - S / 16) := by
  have hK_pos : (0 : QRat) < K := lt_of_lt_of_le hq_pos hqK
  have h4_pos : (0 : QRat) < 4 := by decide
  have h16_pos : (0 : QRat) < 16 := by decide
  have h1_pos : (0 : QRat) < 1 := by decide
  have h4K_pos : (0 : QRat) < 4 * K := mul_pos h4_pos hK_pos
  have h4K_ne : ¬ ((4 * K) ≈ 0) := by rw [eqv_zero_iff]; rw [zero_lt_iff] at h4K_pos; omega
  have hβ_pos : (0 : QRat) < β :=
    (eqv_lt_iff (eqv_refl 0) (eqv_symm hβ_def)).mp (div_pos_of_pos hS0 h4K_pos)
  have hKβ_eqv : K * β ≈ S / 4 := by
    have h1 : 4 * (K * β) ≈ S := by
      have ha : 4 * (K * β) ≈ (4 * K) * β := eqv_symm (mul_assoc 4 K β)
      have hb : (4 * K) * β ≈ (4 * K) * (S / (4 * K)) := mul_congr (eqv_refl _) hβ_def
      exact eqv_trans ha (eqv_trans hb (mul_div_cancel h4K_ne))
    have h2 : K * β ≈ (4 * (K * β)) / 4 := eqv_symm (mul_div_cancel_left_pos h4_pos)
    exact eqv_trans h2 (div_congr h1 (eqv_refl 4) h4_pos)
  have hKβ_pos : (0 : QRat) < K * β := mul_pos hK_pos hβ_pos
  have hKβ_lt : K * β < 1 / 10 := by
    have h1 : S / 4 < (2 / 5) / 4 :=
      mul_lt_mul_of_pos_right hS25 (inv_pos h4_pos)
    have h2 : (2 / 5 : QRat) / 4 ≤ 1 / 10 := by decide
    exact lt_of_lt_of_le ((eqv_lt_iff (eqv_symm hKβ_eqv) (eqv_refl _)).mp h1) h2
  have h1pKβ_pos : (0 : QRat) < 1 + K * β := add_pos h1_pos hKβ_pos
  have hus_pos : (0 : QRat) < u_star := lt_of_lt_of_le h4K_pos hu_star
  have h4Kβ_le_t : 4 * (K * β) ≤ β * u_star := by
    have h1 : 4 * (K * β) ≈ β * (4 * K) := by qrat_ring
    exact (eqv_le_iff (eqv_symm h1) (eqv_refl _)).mp (mul_le_mul_of_nonneg_left hu_star (le_of_lt hβ_pos))
  have hS_le_t : S ≤ β * u_star := by
    have h1 : S ≈ 4 * (K * β) := by
      have h4ne : ¬ ((4 : QRat) ≈ 0) := by decide
      exact eqv_symm (eqv_trans (mul_congr (eqv_refl 4) hKβ_eqv) (mul_div_cancel h4ne))
    exact (eqv_le_iff (eqv_symm h1) (eqv_refl _)).mp h4Kβ_le_t
  have hdt_pos : (0 : QRat) < 1 + β * u_star :=
    add_pos h1_pos (mul_pos hβ_pos hus_pos)
  -- PART 1: Region 1 at u_star
  have hReg1 : (1 + K * β) * R1 K c β u_star ≤ 1 - S / 16 := by
    unfold R1
    have hrew : (1 + K * β) * ((1 + β * (c * u_star + K * (1 - c))) / (1 + β * u_star)) ≈
                ((1 + K * β) * (1 + β * (c * u_star + K * (1 - c)))) / (1 + β * u_star) :=
      mul_div_assoc _ _ _
    rw [eqv_le_iff hrew (eqv_refl _), div_le_iff hdt_pos]
    let t := β * u_star
    let kb := K * β
    have hkb_le_t4 : 4 * kb ≤ t := h4Kβ_le_t
    have hkb_le_t : kb ≤ t := by
      have h1 : kb ≤ 4 * kb := by
        rw [← sub_nonneg_iff]
        have heq : 4 * kb - kb ≈ 3 * kb := by qrat_ring
        exact (eqv_le_iff (eqv_refl 0) (eqv_symm heq)).mp (mul_nonneg (ofNat_nonneg 3) (le_of_lt hKβ_pos))
      exact le_trans h1 hkb_le_t4
    have hnum_eq :
        (1 + K * β) * (1 + β * (c * u_star + K * (1 - c))) ≈
        1 + (2 * kb + c * (t - kb)) + kb * (c * t + (1 - c) * kb) := by
      change (1 + K * β) * (1 + β * (c * u_star + K * (1 - c))) ≈
             1 + (2 * (K * β) + c * (β * u_star - K * β)) + (K * β) * (c * (β * u_star) + (1 - c) * (K * β))
      qrat_ring
    have hlin : 2 * kb + c * (t - kb) ≤ (11 / 16) * t := by
      have h1 : c * (t - kb) ≤ (1 / 4) * (t - kb) :=
        mul_le_mul_of_nonneg_right hc14 (sub_nonneg_iff.mpr hkb_le_t)
      have h2 : 2 * kb + (1 / 4) * (t - kb) ≤ (11 / 16) * t := by
        rw [← sub_nonneg_iff]
        have hid : (11 / 16) * t - (2 * kb + (1 / 4) * (t - kb)) ≈
                   (7 / 16) * (t - 4 * kb) := by
          unfold eqv
          have h11 : (11 : QRat) / 16 = ⟨11, 16, by decide⟩ := rfl
          have h14 : (1 : QRat) / 4 = ⟨1, 4, by decide⟩ := rfl
          have h716 : (7 : QRat) / 16 = ⟨7, 16, by decide⟩ := rfl
          rw [h11, h14, h716]
          simp only [add_num, add_den, sub_num, sub_den, mul_num, mul_den, Int.natCast_mul]
          dsimp only [OfNat.ofNat, QRat.ofNat]
          grind
        exact (eqv_le_iff (eqv_refl 0) (eqv_symm hid)).mp
          (mul_nonneg (by decide : (0 : QRat) ≤ 7 / 16) (sub_nonneg_iff.mpr hkb_le_t4))
      exact le_trans (add_le_add_left h1 (2 * kb)) h2
    have hquad : kb * (c * t + (1 - c) * kb) ≤ (1 / 20) * t := by
      have ht_pos : (0 : QRat) < t := lt_of_lt_of_le hS0 hS_le_t
      have h1 : c * t ≤ (1 / 4) * t := mul_le_mul_of_nonneg_right hc14 (le_of_lt ht_pos)
      have h2 : (1 - c) * kb ≤ 1 * kb := by
        have h1mc : 1 - c ≤ 1 := by
          rw [← sub_nonneg_iff]
          have : 1 - (1 - c) ≈ c := by qrat_ring
          exact (eqv_le_iff (eqv_refl 0) (eqv_symm this)).mp hc0
        exact mul_le_mul_of_nonneg_right h1mc (le_of_lt hKβ_pos)
      have h3 : 1 * kb ≤ (1 / 4) * t := by
        have h4 : (1 / 4 : QRat) * t ≈ t / 4 := by
          have h14 : (1 : QRat) / 4 = ⟨1, 4, by decide⟩ := rfl
          unfold eqv; rw [h14, div_pos_num h4_pos, div_pos_den h4_pos]
          simp only [mul_num, mul_den, Int.natCast_mul]
          dsimp only [OfNat.ofNat, QRat.ofNat]; grind
        rw [eqv_le_iff (one_mul kb) h4, le_div_iff h4_pos]
        exact le_trans (le_of_eqv (mul_comm kb 4)) hkb_le_t4
      have hsum : c * t + (1 - c) * kb ≤ (1 / 2) * t := by
        have hadd := add_le_add h1 (le_trans h2 h3)
        have h12 : (1 / 4 : QRat) * t + (1 / 4) * t ≈ (1 / 2) * t := by
          have h14 : (1 : QRat) / 4 = ⟨1, 4, by decide⟩ := rfl
          have h12' : (1 : QRat) / 2 = ⟨1, 2, by decide⟩ := rfl
          unfold eqv; rw [h14, h12']
          simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; grind
        exact le_trans hadd (le_of_eqv h12)
      have hprod1 : kb * (c * t + (1 - c) * kb) ≤ kb * ((1 / 2) * t) :=
        mul_le_mul_of_nonneg_left hsum (le_of_lt hKβ_pos)
      have hprod2 : kb * ((1 / 2) * t) ≤ (1 / 10) * ((1 / 2) * t) :=
        mul_le_mul_of_nonneg_right (le_of_lt hKβ_lt)
          (mul_nonneg (by decide : (0 : QRat) ≤ 1 / 2) (le_of_lt ht_pos))
      have hprod3 : (1 / 10 : QRat) * ((1 / 2) * t) ≈ (1 / 20) * t := by
        have h110 : (1 : QRat) / 10 = ⟨1, 10, by decide⟩ := rfl
        have h12' : (1 : QRat) / 2 = ⟨1, 2, by decide⟩ := rfl
        have h120 : (1 : QRat) / 20 = ⟨1, 20, by decide⟩ := rfl
        unfold eqv; rw [h110, h12', h120]
        simp only [mul_num, mul_den, Int.natCast_mul]; grind
      exact le_trans hprod1 (le_trans hprod2 (le_of_eqv hprod3))
    have hnum_le_78 : (1 + K * β) * (1 + β * (c * u_star + K * (1 - c))) ≤ 1 + (7 / 8) * t := by
      have ht_pos : (0 : QRat) < t := lt_of_lt_of_le hS0 hS_le_t
      have h1 := add_le_add (add_le_add_left hlin 1) hquad
      have h2 : (1 + (11 / 16) * t) + (1 / 20) * t ≤ 1 + (7 / 8) * t := by
        rw [← sub_nonneg_iff]
        have hid : (1 + (7 / 8) * t) - ((1 + (11 / 16) * t) + (1 / 20) * t) ≈ (11 / 80) * t := by
          have h78 : (7 : QRat) / 8 = ⟨7, 8, by decide⟩ := rfl
          have h1116 : (11 : QRat) / 16 = ⟨11, 16, by decide⟩ := rfl
          have h120 : (1 : QRat) / 20 = ⟨1, 20, by decide⟩ := rfl
          have h1180 : (11 : QRat) / 80 = ⟨11, 80, by decide⟩ := rfl
          unfold eqv; rw [h78, h1116, h120, h1180]
          simp only [add_num, add_den, sub_num, sub_den, mul_num, mul_den, Int.natCast_mul]
          dsimp only [OfNat.ofNat, QRat.ofNat]; grind
        exact (eqv_le_iff (eqv_refl 0) (eqv_symm hid)).mp
          (mul_nonneg (by decide : (0 : QRat) ≤ 11 / 80) (le_of_lt ht_pos))
      exact le_trans (le_of_eqv hnum_eq) (le_trans h1 h2)
    have h78_le : 1 + (7 / 8) * t ≤ (1 - S / 16) * (1 + t) := by
      rw [← sub_nonneg_iff]
      have hid : (1 - S / 16) * (1 + t) - (1 + (7 / 8) * t) ≈
                 ((1 - S) * t + (t - S)) / 16 := by
        have h78 : (7 : QRat) / 8 = ⟨7, 8, by decide⟩ := rfl
        unfold eqv; rw [h78]
        simp only [add_num, add_den, sub_num, sub_den, mul_num, mul_den,
                   div_pos_num h16_pos, div_pos_den h16_pos, Int.natCast_mul]
        dsimp only [OfNat.ofNat, QRat.ofNat]; grind
      have hS1 : S ≤ 1 := le_of_lt (lt_of_lt_of_le hS25 (by decide : (2 / 5 : QRat) ≤ 1))
      have hpos_num : (0 : QRat) ≤ (1 - S) * t + (t - S) :=
        add_nonneg (mul_nonneg (sub_nonneg_iff.mpr hS1) (le_of_lt (lt_of_lt_of_le hS0 hS_le_t)))
          (sub_nonneg_iff.mpr hS_le_t)
      exact (eqv_le_iff (eqv_refl 0) (eqv_symm hid)).mp
        (div_nonneg_of_nonneg_pos hpos_num h16_pos)
    exact le_trans hnum_le_78 h78_le
  -- PART 2: Region 1 monotonicity
  have hReg1_mono : ∀ u : QRat, u_star ≤ u → R1 K c β u ≤ R1 K c β u_star := fun u hu =>
    R1_antitone K c β u_star u (le_of_lt hK_pos) (le_trans hc14 (by decide)) hβ_pos (le_of_lt hus_pos) hu
  -- PART 3b: Region 2 at u_star (bounded directly by Region 1 at u_star)
  have hReg2_us : (1 + K * β) * R2 K q_rat c S β u_star ≤ 1 - S / 16 := by
    have hR2_le_R1 : R2 K q_rat c S β u_star ≤ R1 K c β u_star := by
      unfold R2 R1
      apply div_le_div_of_le_pos _ hdt_pos
      rw [← sub_nonneg_iff]
      have hid : (1 + β * (c * u_star + K * (1 - c))) -
                 ((1 - S) + β * (c * u_star + K * (1 - c) - q_rat * S)) ≈
                 S * (1 + β * q_rat) := by qrat_ring
      have hpos : (0 : QRat) ≤ S * (1 + β * q_rat) :=
        mul_nonneg (le_of_lt hS0) (le_of_lt (add_pos h1_pos (mul_pos hβ_pos hq_pos)))
      exact (eqv_le_iff (eqv_refl 0) (eqv_symm hid)).mp hpos
    exact le_trans (mul_le_mul_of_nonneg_left hR2_le_R1 (le_of_lt h1pKβ_pos)) hReg1
  -- PART 3a: Region 2 at q_rat
  have hReg2_q : (1 + K * β) * R2 K q_rat c S β q_rat ≤ 1 - S / 16 := by
    have hdq_pos : (0 : QRat) < 1 + β * q_rat := add_pos h1_pos (mul_pos hβ_pos hq_pos)
    have hR2q_le : R2 K q_rat c S β q_rat ≤ 1 - S + S / 4 := by
      unfold R2
      rw [div_le_iff hdq_pos, ← sub_nonneg_iff]
      have hS4_eq : S / 4 ≈ K * β := eqv_symm hKβ_eqv
      have hrew : (1 - S + S / 4) * (1 + β * q_rat) -
                  ((1 - S) + β * (c * q_rat + K * (1 - c) - q_rat * S)) ≈
                  (1 - S + K * β) * (1 + β * q_rat) -
                  ((1 - S) + β * (c * q_rat + K * (1 - c) - q_rat * S)) :=
        sub_congr (mul_congr (add_congr (eqv_refl _) hS4_eq) (eqv_refl _)) (eqv_refl _)
      have hid : (1 - S + K * β) * (1 + β * q_rat) -
                 ((1 - S) + β * (c * q_rat + K * (1 - c) - q_rat * S)) ≈
                 K * β * β * q_rat + β * (c * K + (1 - c) * q_rat) := by qrat_ring
      have h1mc : (0 : QRat) ≤ 1 - c := sub_nonneg_iff.mpr (le_trans hc14 (by decide))
      have hpos : (0 : QRat) ≤ K * β * β * q_rat + β * (c * K + (1 - c) * q_rat) :=
        add_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hK_pos) (le_of_lt hβ_pos)) (le_of_lt hβ_pos)) (le_of_lt hq_pos))
          (mul_nonneg (le_of_lt hβ_pos)
            (add_nonneg (mul_nonneg hc0 (le_of_lt hK_pos)) (mul_nonneg h1mc (le_of_lt hq_pos))))
      exact (eqv_le_iff (eqv_refl 0) (eqv_symm (eqv_trans hrew hid))).mp hpos
    have hmul : (1 + K * β) * R2 K q_rat c S β q_rat ≤ (1 + S / 4) * (1 - S + S / 4) := by
      have h1 := mul_le_mul_of_nonneg_left hR2q_le (le_of_lt h1pKβ_pos)
      have h2 : (1 + K * β) * (1 - S + S / 4) ≈ (1 + S / 4) * (1 - S + S / 4) :=
        mul_congr (add_congr (eqv_refl 1) hKβ_eqv) (eqv_refl _)
      exact le_trans h1 (le_of_eqv h2)
    have hpoly : (1 + S / 4) * (1 - S + S / 4) ≤ 1 - S / 16 := by
      rw [← sub_nonneg_iff]
      have hid : (1 - S / 16) - (1 + S / 4) * (1 - S + S / 4) ≈ (7 * S + 3 * (S * S)) / 16 := by
        unfold eqv
        simp only [add_num, add_den, sub_num, sub_den, mul_num, mul_den,
                   div_pos_num h4_pos, div_pos_den h4_pos,
                   div_pos_num h16_pos, div_pos_den h16_pos, Int.natCast_mul]
        dsimp only [OfNat.ofNat, QRat.ofNat]; grind
      have hpos : (0 : QRat) ≤ (7 * S + 3 * (S * S)) / 16 :=
        div_nonneg_of_nonneg_pos
          (add_nonneg (mul_nonneg (ofNat_nonneg 7) (le_of_lt hS0))
            (mul_nonneg (ofNat_nonneg 3) (sq_nonneg S)))
          h16_pos
      exact (eqv_le_iff (eqv_refl 0) (eqv_symm hid)).mp hpos
    exact le_trans hmul hpoly
  -- PART 4: Full Region 2 bound via Möbius endpoint-maximum lemma
  have hReg2_all : ∀ u : QRat, q_rat ≤ u → u ≤ u_star →
      (1 + K * β) * R2 K q_rat c S β u ≤ 1 - S / 16 := by
    intro u hqu huus
    have hd_lo : (0 : QRat) < 1 + β * q_rat := add_pos h1_pos (mul_pos hβ_pos hq_pos)
    have hd_u : (0 : QRat) < 1 + β * u :=
      add_pos h1_pos (mul_pos hβ_pos (lt_of_lt_of_le hq_pos hqu))
    have hmob := mobius_endpoint_max
      ((1 - S) + β * (K * (1 - c) - q_rat * S)) (β * c) β q_rat u_star u hqu huus hd_lo hd_u hdt_pos
    have hR2_rew : ∀ x : QRat,
        R2 K q_rat c S β x ≈
          (((1 - S) + β * (K * (1 - c) - q_rat * S)) + (β * c) * x) / (1 + β * x) := by
      intro x
      unfold R2
      have hnum : (1 - S) + β * (c * x + K * (1 - c) - q_rat * S) ≈
                  ((1 - S) + β * (K * (1 - c) - q_rat * S)) + (β * c) * x := by qrat_ring
      exact mul_congr hnum (eqv_refl _)
    have hbound_lo : (1 + K * β) * (((1 - S) + β * (K * (1 - c) - q_rat * S) + (β * c) * q_rat) / (1 + β * q_rat)) ≤
                     1 - S / 16 :=
      le_trans (le_of_eqv (mul_congr (eqv_refl _) (eqv_symm (hR2_rew q_rat)))) hReg2_q
    have hbound_hi : (1 + K * β) * (((1 - S) + β * (K * (1 - c) - q_rat * S) + (β * c) * u_star) / (1 + β * u_star)) ≤
                     1 - S / 16 :=
      le_trans (le_of_eqv (mul_congr (eqv_refl _) (eqv_symm (hR2_rew u_star)))) hReg2_us
    exact le_trans (le_of_eqv (mul_congr (eqv_refl _) (hR2_rew u)))
      (le_trans (mul_le_mul_of_nonneg_left hmob (le_of_lt h1pKβ_pos))
        (mul_max_le hbound_lo hbound_hi))
  exact ⟨hReg1, hReg1_mono, hReg2_q, hReg2_us, hReg2_all⟩

/-! ## Section 5: Exact Kernel-Checked Mahler `3/2` `p_2`-Skip Certificate -/

/-- Exact numerator `c_j` of the `j`-th renewal state `b_j = c_j / 2^(j+1)` of `P_0` for `3/2`. -/
def orbitNum : Nat → Nat
  | 0 => 1
  | j + 1 =>
    if 3 * orbitNum j ≤ 2 ^ (j + 1) then 3 * orbitNum j else 3 * orbitNum j - 2 ^ (j + 1)

theorem orbitNum_pos (j : Nat) : 0 < orbitNum j := by
  induction j with
  | zero => decide
  | succ j ih =>
    unfold orbitNum
    split <;> omega

theorem orbitNum_le (j : Nat) : orbitNum j ≤ 2 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    unfold orbitNum
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
    split <;> omega

/-- Exact `QRat` renewal state `b_j = orbitNum j / 2^(j+1) ∈ (0, 1/2]`. -/
def orbitState (j : Nat) : QRat :=
  QRat.mk' (orbitNum j : Int) (2 ^ (j + 1)) (Nat.pow_pos (by omega))

theorem orbitState_pos (j : Nat) : (0 : QRat) < orbitState j := by
  rw [zero_lt_iff]
  exact Int.natCast_pos.mpr (orbitNum_pos j)

theorem orbitState_zero_eqv : orbitState 0 ≈ 1 / 2 := by decide

theorem orbitState_le_one_third_iff (j : Nat) :
    orbitState j ≤ 1 / 3 ↔ 3 * orbitNum j ≤ 2 ^ (j + 1) := by
  have h13 : (1 : QRat) / 3 = ⟨1, 3, by decide⟩ := rfl
  rw [h13]
  change (orbitNum j : Int) * 3 ≤ 1 * ((2 ^ (j + 1) : Nat) : Int) ↔ 3 * orbitNum j ≤ 2 ^ (j + 1)
  omega

/-- Structurally recursive row sum for jumps returning to `1/2`. -/
def sumJumpRow (row : Nat → QRat) : Nat → QRat
  | 0 => 0
  | k + 1 =>
    sumJumpRow row k +
      if orbitState k ≤ 1 / 3 then 0
      else row k * ((1 / 3) / orbitState k)

/-- Exact `QRat` Mahler `3/2` Markov chain distribution `P_0^n(δ_{1/2})(b_j)`. -/
def mahler32_P0_dist : Nat → Nat → QRat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, j + 1 =>
    if orbitState j ≤ 1 / 3 then
      mahler32_P0_dist n j
    else
      mahler32_P0_dist n j * (1 - (1 / 3) / orbitState j)
  | n + 1, 0 => sumJumpRow (mahler32_P0_dist n) (n + 1)

/-- Structurally recursive row sum for Perron word-count returns to `1/2`. -/
def sumCountRow (row : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    sumCountRow row k + if 3 * orbitNum k ≤ 2 ^ (k + 1) then 0 else row k

/-- Pure `Nat` Perron word-count renewal chain corresponding to `P_0`. -/
def mahler32_count : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, j + 1 => mahler32_count n j
  | n + 1, 0 => sumCountRow (mahler32_count n) (n + 1)

theorem orbitState_step_le {j : Nat} (h : 3 * orbitNum j ≤ 2 ^ (j + 1)) :
    (3 / 2 : QRat) * orbitState j ≈ orbitState (j + 1) := by
  have hnum : orbitNum (j + 1) = 3 * orbitNum j := by
    conv => lhs; unfold orbitNum
    simp [h]
  have h32 : (3 : QRat) / 2 = ⟨3, 2, by decide⟩ := rfl
  unfold eqv; rw [h32]
  change (3 * (orbitNum j : Int)) * ((2 ^ (j + 2) : Nat) : Int) =
         (orbitNum (j + 1) : Int) * ((2 * 2 ^ (j + 1) : Nat) : Int)
  rw [hnum, Nat.pow_succ, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
  grind

theorem orbitState_step_gt {j : Nat} (h : ¬ (3 * orbitNum j ≤ 2 ^ (j + 1))) :
    (2 * orbitState j) * (1 - (1 / 3) / orbitState j) ≈ (2 / 3) * (2 * orbitState (j + 1)) := by
  have hnum : orbitNum (j + 1) = 3 * orbitNum j - 2 ^ (j + 1) := by
    conv => lhs; unfold orbitNum
    simp [h]
  have hpos := orbitState_pos j
  have h13 : (1 : QRat) / 3 = ⟨1, 3, by decide⟩ := rfl
  have h23 : (2 : QRat) / 3 = ⟨2, 3, by decide⟩ := rfl
  unfold eqv
  rw [h13, h23]
  simp only [mul_num, mul_den, sub_num, sub_den, div_pos_num hpos, div_pos_den hpos, Int.natCast_mul]
  dsimp only [OfNat.ofNat, QRat.ofNat, orbitState, QRat.mk']
  have hsub : ((orbitNum (j + 1) : Nat) : Int) = 3 * (orbitNum j : Int) - ((2 ^ (j + 1) : Nat) : Int) := by
    rw [hnum]; omega
  rw [hsub]
  have hpow : ((2 ^ (j + 2) : Nat) : Int) = 2 * ((2 ^ (j + 1) : Nat) : Int) := by
    rw [Nat.pow_succ, Int.natCast_mul]; grind
  rw [hpow]
  grind

theorem orbitState_jump_weight (j : Nat) :
    (2 * orbitState j) * ((1 / 3) / orbitState j) ≈ 2 / 3 := by
  have hpos := orbitState_pos j
  have h13 : (1 : QRat) / 3 = ⟨1, 3, by decide⟩ := rfl
  have h23 : (2 : QRat) / 3 = ⟨2, 3, by decide⟩ := rfl
  unfold eqv; rw [h13, h23]
  simp only [mul_num, mul_den, div_pos_num hpos, div_pos_den hpos, Int.natCast_mul]
  dsimp only [OfNat.ofNat, QRat.ofNat, orbitState, QRat.mk']
  grind

/-- Exact Perron-normalization correspondence for ALL `n, j : Nat`! -/
theorem mahler32_perron_exact (n : Nat) :
    ∀ j : Nat,
      mahler32_P0_dist n j ≈
        (2 / 3 : QRat) ^ n * (2 * orbitState j) * QRat.ofNat (mahler32_count n j) := by
  induction n with
  | zero =>
    intro j
    cases j with
    | zero => decide
    | succ j =>
      change (0 : QRat) ≈ (2 / 3 : QRat) ^ 0 * (2 * orbitState (j + 1)) * QRat.ofNat 0
      unfold eqv
      simp only [mul_num, mul_den, ofNat_num, ofNat_den, Int.natCast_mul]
      dsimp only [OfNat.ofNat, QRat.ofNat]; grind
  | succ n ih =>
    intro j
    cases j with
    | succ j =>
      change (if orbitState j ≤ 1 / 3 then mahler32_P0_dist n j
              else mahler32_P0_dist n j * (1 - (1 / 3) / orbitState j)) ≈
             (2 / 3 : QRat) ^ (n + 1) * (2 * orbitState (j + 1)) * QRat.ofNat (mahler32_count n j)
      have hih := ih j
      by_cases hle : orbitState j ≤ 1 / 3
      · simp only [hle, ↓reduceIte]
        have hnat : 3 * orbitNum j ≤ 2 ^ (j + 1) := (orbitState_le_one_third_iff j).mp hle
        have hstep := orbitState_step_le hnat
        have h23_step : (2 / 3 : QRat) * (2 * orbitState (j + 1)) ≈ 2 * orbitState j := by
          have h1 : (2 / 3 : QRat) * (2 * orbitState (j + 1)) ≈
                    (2 / 3 : QRat) * (2 * ((3 / 2 : QRat) * orbitState j)) :=
            mul_congr (eqv_refl _) (mul_congr (eqv_refl 2) (eqv_symm hstep))
          have h2 : (2 / 3 : QRat) * (2 * ((3 / 2 : QRat) * orbitState j)) ≈ 2 * orbitState j := by
            have h23 : (2 : QRat) / 3 = ⟨2, 3, by decide⟩ := rfl
            have h32 : (3 : QRat) / 2 = ⟨3, 2, by decide⟩ := rfl
            unfold eqv; rw [h23, h32]
            simp only [mul_num, mul_den, Int.natCast_mul]
            dsimp only [OfNat.ofNat, QRat.ofNat]; grind
          exact eqv_trans h1 h2
        have hp : (2 / 3 : QRat) ^ (n + 1) ≈ (2 / 3 : QRat) ^ n * (2 / 3 : QRat) := pow_succ _ n
        have hrhs :
            (2 / 3 : QRat) ^ (n + 1) * (2 * orbitState (j + 1)) * QRat.ofNat (mahler32_count n j) ≈
            (2 / 3 : QRat) ^ n * (2 * orbitState j) * QRat.ofNat (mahler32_count n j) := by
          have ha : (2 / 3 : QRat) ^ (n + 1) * (2 * orbitState (j + 1)) ≈
                    (2 / 3 : QRat) ^ n * ((2 / 3 : QRat) * (2 * orbitState (j + 1))) :=
            eqv_trans (mul_congr hp (eqv_refl _)) (mul_assoc _ _ _)
          have hb : (2 / 3 : QRat) ^ n * ((2 / 3 : QRat) * (2 * orbitState (j + 1))) ≈
                    (2 / 3 : QRat) ^ n * (2 * orbitState j) :=
            mul_congr (eqv_refl _) h23_step
          exact mul_congr (eqv_trans ha hb) (eqv_refl _)
        exact eqv_trans hih (eqv_symm hrhs)
      · simp only [hle, ↓reduceIte]
        have hnat : ¬ (3 * orbitNum j ≤ 2 ^ (j + 1)) := fun h => hle ((orbitState_le_one_third_iff j).mpr h)
        have hstep := orbitState_step_gt hnat
        have hp : (2 / 3 : QRat) ^ (n + 1) ≈ (2 / 3 : QRat) ^ n * (2 / 3 : QRat) := pow_succ _ n
        have h1 :
            mahler32_P0_dist n j * (1 - (1 / 3) / orbitState j) ≈
            ((2 / 3 : QRat) ^ n * (2 * orbitState j) * QRat.ofNat (mahler32_count n j)) *
              (1 - (1 / 3) / orbitState j) :=
          mul_congr hih (eqv_refl _)
        have h2 :
            ((2 / 3 : QRat) ^ n * (2 * orbitState j) * QRat.ofNat (mahler32_count n j)) *
              (1 - (1 / 3) / orbitState j) ≈
            (2 / 3 : QRat) ^ n * ((2 * orbitState j) * (1 - (1 / 3) / orbitState j)) *
              QRat.ofNat (mahler32_count n j) := by qrat_ring
        have h3 :
            (2 / 3 : QRat) ^ n * ((2 * orbitState j) * (1 - (1 / 3) / orbitState j)) *
              QRat.ofNat (mahler32_count n j) ≈
            (2 / 3 : QRat) ^ n * ((2 / 3 : QRat) * (2 * orbitState (j + 1))) *
              QRat.ofNat (mahler32_count n j) :=
          mul_congr (mul_congr (eqv_refl _) hstep) (eqv_refl _)
        have h4 :
            (2 / 3 : QRat) ^ n * ((2 / 3 : QRat) * (2 * orbitState (j + 1))) *
              QRat.ofNat (mahler32_count n j) ≈
            (2 / 3 : QRat) ^ (n + 1) * (2 * orbitState (j + 1)) *
              QRat.ofNat (mahler32_count n j) :=
          mul_congr (eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_congr (eqv_symm hp) (eqv_refl _))) (eqv_refl _)
        exact eqv_trans h1 (eqv_trans h2 (eqv_trans h3 h4))
    | zero =>
      -- Prove the sum equality for arbitrary upper limit m
      have hsum : ∀ m : Nat,
          sumJumpRow (mahler32_P0_dist n) m ≈
            (2 / 3 : QRat) ^ (n + 1) * (2 * orbitState 0) * QRat.ofNat (sumCountRow (mahler32_count n) m) := by
        intro m
        induction m with
        | zero =>
          change (0 : QRat) ≈ (2 / 3 : QRat) ^ (n + 1) * (2 * orbitState 0) * QRat.ofNat 0
          unfold eqv
          simp only [mul_num, mul_den, ofNat_num, ofNat_den, Int.natCast_mul]
          dsimp only [OfNat.ofNat, QRat.ofNat]; grind
        | succ k ihk =>
          change sumJumpRow (mahler32_P0_dist n) k +
                   (if orbitState k ≤ 1 / 3 then 0 else mahler32_P0_dist n k * ((1 / 3) / orbitState k)) ≈
                 (2 / 3 : QRat) ^ (n + 1) * (2 * orbitState 0) *
                   QRat.ofNat (sumCountRow (mahler32_count n) k +
                     if 3 * orbitNum k ≤ 2 ^ (k + 1) then 0 else mahler32_count n k)
          have h2o0 : (2 : QRat) * orbitState 0 ≈ 1 := by decide
          by_cases hle : orbitState k ≤ 1 / 3
          · have hnat : 3 * orbitNum k ≤ 2 ^ (k + 1) := (orbitState_le_one_third_iff k).mp hle
            simp only [hle, hnat, ↓reduceIte, Nat.add_zero]
            exact eqv_trans (add_zero _) ihk
          · have hnat : ¬ (3 * orbitNum k ≤ 2 ^ (k + 1)) := fun h => hle ((orbitState_le_one_third_iff k).mpr h)
            simp only [hle, hnat, ↓reduceIte]
            have hterm :
                mahler32_P0_dist n k * ((1 / 3) / orbitState k) ≈
                (2 / 3 : QRat) ^ (n + 1) * (2 * orbitState 0) * QRat.ofNat (mahler32_count n k) := by
              have h1 := mul_congr (ih k) (eqv_refl ((1 / 3) / orbitState k))
              have h2 :
                  ((2 / 3 : QRat) ^ n * (2 * orbitState k) * QRat.ofNat (mahler32_count n k)) *
                    ((1 / 3) / orbitState k) ≈
                  (2 / 3 : QRat) ^ n * ((2 * orbitState k) * ((1 / 3) / orbitState k)) *
                    QRat.ofNat (mahler32_count n k) := by qrat_ring
              have h3 :
                  (2 / 3 : QRat) ^ n * ((2 * orbitState k) * ((1 / 3) / orbitState k)) *
                    QRat.ofNat (mahler32_count n k) ≈
                  (2 / 3 : QRat) ^ n * (2 / 3 : QRat) * QRat.ofNat (mahler32_count n k) :=
                mul_congr (mul_congr (eqv_refl _) (orbitState_jump_weight k)) (eqv_refl _)
              have hp : (2 / 3 : QRat) ^ n * (2 / 3 : QRat) ≈ (2 / 3 : QRat) ^ (n + 1) :=
                eqv_symm (pow_succ _ n)
              have h4 :
                  (2 / 3 : QRat) ^ n * (2 / 3 : QRat) * QRat.ofNat (mahler32_count n k) ≈
                  (2 / 3 : QRat) ^ (n + 1) * (2 * orbitState 0) * QRat.ofNat (mahler32_count n k) :=
                mul_congr (eqv_trans hp (eqv_symm (eqv_trans (mul_congr (eqv_refl _) h2o0) (mul_one _)))) (eqv_refl _)
              exact eqv_trans h1 (eqv_trans h2 (eqv_trans h3 h4))
            have hadd_nat :
                QRat.ofNat (sumCountRow (mahler32_count n) k + mahler32_count n k) ≈
                QRat.ofNat (sumCountRow (mahler32_count n) k) + QRat.ofNat (mahler32_count n k) :=
              ofNat_add _ _
            exact eqv_trans (add_congr ihk hterm)
              (eqv_trans (eqv_symm (mul_add _ _ _)) (mul_congr (eqv_refl _) (eqv_symm hadd_nat)))
      exact hsum (n + 1)

theorem mahler32_return_prob_exact (n : Nat) :
    mahler32_P0_dist n 0 ≈ (2 / 3 : QRat) ^ n * QRat.ofNat (mahler32_count n 0) := by
  have h1 := mahler32_perron_exact n 0
  have h2o0 : (2 : QRat) * orbitState 0 ≈ 1 := by decide
  have h2 : (2 / 3 : QRat) ^ n * (2 * orbitState 0) * QRat.ofNat (mahler32_count n 0) ≈
            (2 / 3 : QRat) ^ n * QRat.ofNat (mahler32_count n 0) :=
    mul_congr (eqv_trans (mul_congr (eqv_refl _) h2o0) (mul_one _)) (eqv_refl _)
  exact eqv_trans h1 h2

/-- Pure `Nat` verifier for `p_n ≥ 3328 / 6561` on `3 ≤ n ≤ 17`. -/
def checkReturnProbs3to17 : Bool :=
  (List.range 15).all fun i =>
    let n := i + 3
    3328 * 3 ^ n ≤ 6561 * 2 ^ n * mahler32_count n 0

theorem checkReturnProbs3to17_true : checkReturnProbs3to17 = true := by decide

theorem mahler32_return_probs_ge (n : Nat) (hlo : 3 ≤ n) (hhi : n ≤ 17) :
    (3328 : QRat) / 6561 ≤ mahler32_P0_dist n 0 := by
  have hcheck : 3328 * 3 ^ n ≤ 6561 * 2 ^ n * mahler32_count n 0 := by
    have hmem : n - 3 ∈ List.range 15 := List.mem_range.mpr (by omega)
    have hall := List.all_eq_true.mp checkReturnProbs3to17_true (n - 3) hmem
    have heq : (n - 3) + 3 = n := by omega
    simp only [heq, decide_eq_true_eq] at hall
    exact hall
  rw [eqv_le_iff (eqv_refl _) (mahler32_return_prob_exact n)]
  have h23 : (2 : QRat) / 3 = ⟨2, 3, by decide⟩ := rfl
  have h3328 : (3328 : QRat) / 6561 = ⟨3328, 6561, by decide⟩ := rfl
  rw [h23, h3328]
  change (3328 : Int) * ((3 ^ n * 1 : Nat) : Int) ≤
         ((2 : Int) ^ n * (mahler32_count n 0 : Int)) * (6561 : Int)
  have hnat_int : ((3328 * 3 ^ n : Nat) : Int) ≤ ((6561 * 2 ^ n * mahler32_count n 0 : Nat) : Int) :=
    Int.ofNat_le.mpr hcheck
  simp only [Int.natCast_mul, Int.natCast_pow] at hnat_int ⊢
  grind

/-- Exact integer square certificate `800000000000 < 894441^2`. -/
theorem sqrt5_kappa0_int_cert : 800000000000 < 894441 ^ 2 := by decide

/-- Consequence for any rational approximation `s` with `s^2 ≤ 5`: `11317/100000 < (16/27)*(1 - (1 + s)/4)`. -/
theorem sqrt5_kappa0_qrat_bound (s : QRat) (hs : s * s ≤ 5) :
    (11317 : QRat) / 100000 < (16 / 27) * (1 - (1 + s) / 4) := by
  -- Equivalent to s < 894441 / 400000, proved from s^2 ≤ 5 < (894441 / 400000)^2
  have hsq_lt : (5 : QRat) < ((894441 : QRat) / 400000) * ((894441 : QRat) / 400000) := by decide
  have hs_lt : s < (894441 : QRat) / 400000 := by
    by_cases hge : (894441 : QRat) / 400000 ≤ s
    · exfalso
      have hpos : (0 : QRat) ≤ (894441 : QRat) / 400000 := by decide
      have h1 : ((894441 : QRat) / 400000) * ((894441 : QRat) / 400000) ≤ s * s :=
        le_trans (mul_le_mul_of_nonneg_left hge hpos)
          (mul_le_mul_of_nonneg_right hge (le_trans hpos hge))
      have h2 : (5 : QRat) < 5 := lt_of_lt_of_le hsq_lt (le_trans h1 hs)
      change (5 : Int) * 1 < (5 : Int) * 1 at h2; omega
    · exact lt_of_not_le hge
  have hdiff :
      (16 / 27 : QRat) * (1 - (1 + s) / 4) - (11317 / 100000 : QRat) ≈
      (4 / 27 : QRat) * ((894441 / 400000 : QRat) - s) := by
    have h16 : (16 : QRat) / 27 = ⟨16, 27, by decide⟩ := rfl
    have h4 : (4 : QRat) / 27 = ⟨4, 27, by decide⟩ := rfl
    have h11 : (11317 : QRat) / 100000 = ⟨11317, 100000, by decide⟩ := rfl
    have h89 : (894441 : QRat) / 400000 = ⟨894441, 400000, by decide⟩ := rfl
    have h4pos : (0 : QRat) < 4 := by decide
    unfold eqv; rw [h16, h4, h11, h89]
    simp only [add_num, add_den, sub_num, sub_den, mul_num, mul_den,
               div_pos_num h4pos, div_pos_den h4pos, Int.natCast_mul]
    dsimp only [OfNat.ofNat, QRat.ofNat]; grind
  rw [← sub_pos_iff]
  exact (eqv_lt_iff (eqv_refl 0) (eqv_symm hdiff)).mp
    (mul_pos (by decide : (0 : QRat) < 4 / 27) (sub_pos_iff.mpr hs_lt))

/-- Exact Mahler `3/2` `p_2`-skipping parameters (`m_pre = 18, r_max = 14, m_tot = 21`). -/
def m32_uStar : QRat := 3 * (3 / 2 : QRat) ^ 14
def m32_cM : QRat := (2 / 3 : QRat) ^ 21
def m32_beta : QRat := 1 / 20000
def m32_pHit : QRat := 6656 / 19683
def m32_kappa0 : QRat := 11317 / 100000
def m32_S : QRat := m32_kappa0 * m32_pHit
def m32_r0 : QRat :=
  (1 + 6 * m32_beta) *
    QRat.max (R1 6 m32_cM m32_beta m32_uStar)
      (QRat.max (R2 6 2 m32_cM m32_S m32_beta 2) (R2 6 2 m32_cM m32_S m32_beta m32_uStar))

theorem m32_v1_bound :
    (1 + 6 * m32_beta) * R1 6 m32_cM m32_beta m32_uStar ≤ 962219 / 1000000 := by decide

theorem m32_v2a_bound :
    (1 + 6 * m32_beta) * R2 6 2 m32_cM m32_S m32_beta 2 ≤ 962219 / 1000000 := by decide

theorem m32_v2b_bound :
    (1 + 6 * m32_beta) * R2 6 2 m32_cM m32_S m32_beta m32_uStar ≤ 962219 / 1000000 := by decide

/--
**Theorem (`mahler32_p2_skip_certificate`)**:
Exact kernel-verified Mahler `3/2` `p_2`-skipping certificate (ZERO `native_decide`):
1. `∀ n, 3 ≤ n → n ≤ 17 → 3328 / 6561 ≤ mahler32_P0_dist n 0` (exact return probabilities of `P_0` from `1/2`).
2. `800000000000 < 894441 ^ 2` and `∀ s : QRat, s * s ≤ 5 → 11317/100000 < (16/27)*(1 - (1 + s)/4)`.
3. Exact contraction `m32_r0 ≤ 962219 / 1000000` (and uniformly across all `u ≥ m32_uStar` in Region 1
   and all `u ∈ [2, m32_uStar]` in Region 2).
-/
theorem mahler32_p2_skip_certificate :
    (∀ n : Nat, 3 ≤ n → n ≤ 17 → (3328 : QRat) / 6561 ≤ mahler32_P0_dist n 0) ∧
    (800000000000 < 894441 ^ 2) ∧
    (∀ s : QRat, s * s ≤ 5 → (11317 : QRat) / 100000 < (16 / 27) * (1 - (1 + s) / 4)) ∧
    (m32_r0 ≤ 962219 / 1000000) ∧
    (∀ u : QRat, m32_uStar ≤ u → (1 + 6 * m32_beta) * R1 6 m32_cM m32_beta u ≤ 962219 / 1000000) ∧
    (∀ u : QRat, 2 ≤ u → u ≤ m32_uStar →
      (1 + 6 * m32_beta) * R2 6 2 m32_cM m32_S m32_beta u ≤ 962219 / 1000000) := by
  have hr0 : m32_r0 ≤ 962219 / 1000000 := by
    unfold m32_r0
    exact mul_max_le m32_v1_bound (mul_max_le m32_v2a_bound m32_v2b_bound)
  have h1p6b_pos : (0 : QRat) < 1 + 6 * m32_beta := by decide
  have hR1_all : ∀ u : QRat, m32_uStar ≤ u →
      (1 + 6 * m32_beta) * R1 6 m32_cM m32_beta u ≤ 962219 / 1000000 := by
    intro u hu
    have hmono := R1_antitone 6 m32_cM m32_beta m32_uStar u
      (by decide) (by decide) (by decide) (by decide) hu
    exact le_trans (mul_le_mul_of_nonneg_left hmono (le_of_lt h1p6b_pos)) m32_v1_bound
  have hR2_all : ∀ u : QRat, 2 ≤ u → u ≤ m32_uStar →
      (1 + 6 * m32_beta) * R2 6 2 m32_cM m32_S m32_beta u ≤ 962219 / 1000000 := by
    intro u h2u huus
    have hβ_pos : (0 : QRat) < m32_beta := by decide
    have hd_lo : (0 : QRat) < 1 + m32_beta * 2 := by decide
    have hd_hi : (0 : QRat) < 1 + m32_beta * m32_uStar := by decide
    have hd_u : (0 : QRat) < 1 + m32_beta * u :=
      add_pos (by decide) (mul_pos hβ_pos (lt_of_lt_of_le (by decide : (0 : QRat) < 2) h2u))
    have hmob := mobius_endpoint_max
      ((1 - m32_S) + m32_beta * (6 * (1 - m32_cM) - 2 * m32_S)) (m32_beta * m32_cM) m32_beta
      2 m32_uStar u h2u huus hd_lo hd_u hd_hi
    have hrew : ∀ x : QRat,
        R2 6 2 m32_cM m32_S m32_beta x ≈
          (((1 - m32_S) + m32_beta * (6 * (1 - m32_cM) - 2 * m32_S)) + (m32_beta * m32_cM) * x) /
            (1 + m32_beta * x) := by
      intro x; unfold R2
      have hnum : (1 - m32_S) + m32_beta * (m32_cM * x + 6 * (1 - m32_cM) - 2 * m32_S) ≈
                  ((1 - m32_S) + m32_beta * (6 * (1 - m32_cM) - 2 * m32_S)) + (m32_beta * m32_cM) * x := by
        qrat_ring
      exact mul_congr hnum (eqv_refl _)
    have hlo_b : (1 + 6 * m32_beta) *
        (((1 - m32_S) + m32_beta * (6 * (1 - m32_cM) - 2 * m32_S) + (m32_beta * m32_cM) * 2) /
          (1 + m32_beta * 2)) ≤ 962219 / 1000000 :=
      le_trans (le_of_eqv (mul_congr (eqv_refl _) (eqv_symm (hrew 2)))) m32_v2a_bound
    have hhi_b : (1 + 6 * m32_beta) *
        (((1 - m32_S) + m32_beta * (6 * (1 - m32_cM) - 2 * m32_S) + (m32_beta * m32_cM) * m32_uStar) /
          (1 + m32_beta * m32_uStar)) ≤ 962219 / 1000000 :=
      le_trans (le_of_eqv (mul_congr (eqv_refl _) (eqv_symm (hrew m32_uStar)))) m32_v2b_bound
    exact le_trans (le_of_eqv (mul_congr (eqv_refl _) (hrew u)))
      (le_trans (mul_le_mul_of_nonneg_left hmob (le_of_lt h1p6b_pos))
        (mul_max_le hlo_b hhi_b))
  exact ⟨mahler32_return_probs_ge, sqrt5_kappa0_int_cert, sqrt5_kappa0_qrat_bound, hr0, hR1_all, hR2_all⟩

/-! ## Section 6: Near-Zero Run-Length Lemma for All Coprime `2 ≤ q < p` -/

/-- Coprime non-divisibility lower bound: if `q^(t0+1) ∤ r` and `gcd(p, q) = gcd(M, q) = 1`,
then `|(r * M * p^t0) / q^(t0+1) - n| ≥ 1 / q^(t0+1)` for every integer `n`. -/
theorem coprime_remainder_lower_bound (p q M t0 : Nat) (r n : Int)
    (hq : 2 ≤ q) (hpq_cop : Nat.Coprime p q) (hMq_cop : Nat.Coprime M q)
    (hndvd : ¬ ((q ^ (t0 + 1) : Int) ∣ r)) :
    1 / (QRat.ofNat q ^ (t0 + 1)) ≤
      QRat.abs (QRat.ofInt (r * (M : Int) * (p : Int) ^ t0) / (QRat.ofNat q ^ (t0 + 1)) - QRat.ofInt n) := by
  have hqpow_pos_nat : 0 < q ^ (t0 + 1) := Nat.pow_pos (by omega)
  have hqpow_pos : (0 : QRat) < QRat.ofNat q ^ (t0 + 1) := pow_pos (ofNat_pos (by omega)) (t0 + 1)
  -- Show the numerator r * M * p^t0 - n * q^(t0+1) is nonzero
  have hne_zero : r * (M : Int) * (p : Int) ^ t0 - n * ((q ^ (t0 + 1) : Nat) : Int) ≠ 0 := by
    intro h0
    have hdvd_prod : ((q ^ (t0 + 1) : Nat) : Int) ∣ r * ((M * p ^ t0 : Nat) : Int) := by
      refine ⟨n, ?_⟩
      simp only [Int.natCast_mul, Int.natCast_pow]
      grind
    have hdvd_nat : q ^ (t0 + 1) ∣ r.natAbs * (M * p ^ t0) := by
      have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_prod
      rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at h1
      exact h1
    have hcop_all : Nat.Coprime (q ^ (t0 + 1)) (M * p ^ t0) := by
      have hcop1 : Nat.Coprime q M := hMq_cop.symm
      have hcop2 : Nat.Coprime q (p ^ t0) := (hpq_cop.symm).pow_right t0
      exact (hcop1.mul_right hcop2).pow_left (t0 + 1)
    have hdvd_rabs : q ^ (t0 + 1) ∣ r.natAbs := hcop_all.dvd_of_dvd_mul_right hdvd_nat
    apply hndvd
    have h2 : ((q ^ (t0 + 1) : Nat) : Int) ∣ r := Int.ofNat_dvd_left.mpr hdvd_rabs
    simpa [Int.natCast_pow] using h2
  -- Rewrite the difference over common denominator q^(t0+1)
  have hrew :
      QRat.ofInt (r * (M : Int) * (p : Int) ^ t0) / (QRat.ofNat q ^ (t0 + 1)) - QRat.ofInt n ≈
      QRat.ofInt (r * (M : Int) * (p : Int) ^ t0 - n * ((q ^ (t0 + 1) : Nat) : Int)) /
        (QRat.ofNat q ^ (t0 + 1)) := by
    unfold eqv
    simp only [sub_num, sub_den, div_pos_num hqpow_pos, div_pos_den hqpow_pos,
               ofInt_num, ofInt_den, Int.natCast_mul, Int.natCast_one]
    have hqnum : (QRat.ofNat q ^ (t0 + 1)).num = ((q ^ (t0 + 1) : Nat) : Int) := by
      change ((q : Int) ^ (t0 + 1)) = ((q ^ (t0 + 1) : Nat) : Int)
      simp [Int.natCast_pow]
    have hqden : (QRat.ofNat q ^ (t0 + 1)).den = 1 := Nat.one_pow (t0 + 1)
    rw [hqnum, hqden]
    simp only [Int.natCast_one]
    grind
  rw [eqv_le_iff (eqv_refl _) (abs_congr hrew)]
  have habs_div :
      QRat.abs (QRat.ofInt (r * (M : Int) * (p : Int) ^ t0 - n * ((q ^ (t0 + 1) : Nat) : Int)) /
        (QRat.ofNat q ^ (t0 + 1))) ≈
      QRat.ofNat (r * (M : Int) * (p : Int) ^ t0 - n * ((q ^ (t0 + 1) : Nat) : Int)).natAbs /
        (QRat.ofNat q ^ (t0 + 1)) := by
    unfold eqv
    change (((QRat.ofInt _ / (QRat.ofNat q ^ (t0 + 1))).num.natAbs : Int) *
             ((QRat.ofNat _ / (QRat.ofNat q ^ (t0 + 1))).den : Int)) =
           ((QRat.ofNat _ / (QRat.ofNat q ^ (t0 + 1))).num *
             ((QRat.ofInt _ / (QRat.ofNat q ^ (t0 + 1))).den : Int))
    rw [div_pos_num hqpow_pos, div_pos_den hqpow_pos, div_pos_num hqpow_pos, div_pos_den hqpow_pos]
    simp only [ofInt_num, ofInt_den, ofNat_num, ofNat_den, Int.natAbs_mul, Int.natAbs_natCast, Int.natCast_mul]
  rw [eqv_le_iff (eqv_refl _) habs_div]
  apply div_le_div_of_le_pos _ hqpow_pos
  have hge1 : 1 ≤ (r * (M : Int) * (p : Int) ^ t0 - n * ((q ^ (t0 + 1) : Nat) : Int)).natAbs := by
    omega
  exact ofNat_le_ofNat hge1

/--
**Theorem (`near_zero_run_bound_all_pq`)**:
For ALL `2 ≤ q < p`, ALL `t0 ≤ t1`, and ANY sequences `n : Nat → Int`, `η : Nat → QRat`
satisfying `|η t| < 1 / (p + q)` on `[t0, t1]` and `q * n (t + 1) - p * n t = p * η t - q * η (t + 1)`
on `[t0, t1 - 1]`:
1. Exact step propagation: for every `t ∈ [t0, t1 - 1]`,
   `q * n (t + 1) = p * n t` AND `η (t + 1) ≈ (p / q) * η t`.
2. Iterated exact amplification: `η t1 ≈ (p / q) ^ (t1 - t0) * η t0`.
3. Given the initial lower bound `1 / q ^ (t0 + 1) ≤ |η t0|`, proves the exact integer
   run-length bound `p ^ (t1 - t0) < q ^ t1`.
-/
theorem near_zero_run_bound_all_pq (p q t0 t1 : Nat) (hq : 2 ≤ q) (hpq : q < p)
    (_hcop : Nat.Coprime p q) (ht : t0 ≤ t1)
    (n : Nat → Int) (η : Nat → QRat)
    (h_small : ∀ t : Nat, t0 ≤ t → t ≤ t1 → QRat.abs (η t) < 1 / QRat.ofNat (p + q))
    (h_rec : ∀ t : Nat, t0 ≤ t → t < t1 →
      QRat.ofInt ((q : Int) * n (t + 1) - (p : Int) * n t) ≈
        QRat.ofNat p * η t - QRat.ofNat q * η (t + 1))
    (h_lb : 1 / (QRat.ofNat q ^ (t0 + 1)) ≤ QRat.abs (η t0)) :
    (∀ t : Nat, t0 ≤ t → t < t1 →
      (q : Int) * n (t + 1) = (p : Int) * n t ∧ η (t + 1) ≈ (QRat.ofNat p / QRat.ofNat q) * η t) ∧
    (η t1 ≈ (QRat.ofNat p / QRat.ofNat q) ^ (t1 - t0) * η t0) ∧
    (p ^ (t1 - t0) < q ^ t1) := by
  have hp_pos : (0 : QRat) < QRat.ofNat p := ofNat_pos (by omega)
  have hq_pos : (0 : QRat) < QRat.ofNat q := ofNat_pos (by omega)
  have hpq_pos : (0 : QRat) < QRat.ofNat (p + q) := ofNat_pos (by omega)
  -- Part 1: exact step propagation
  have hstep : ∀ t : Nat, t0 ≤ t → t < t1 →
      (q : Int) * n (t + 1) = (p : Int) * n t ∧ η (t + 1) ≈ (QRat.ofNat p / QRat.ofNat q) * η t := by
    intro t ht0 htt1
    have hrec_t := h_rec t ht0 htt1
    have hst := h_small t ht0 (by omega)
    have hst1 := h_small (t + 1) (by omega) (by omega)
    have habs_lt1 : QRat.abs (QRat.ofInt ((q : Int) * n (t + 1) - (p : Int) * n t)) < 1 := by
      have h1 : QRat.abs (QRat.ofInt ((q : Int) * n (t + 1) - (p : Int) * n t)) ≈
                QRat.abs (QRat.ofNat p * η t - QRat.ofNat q * η (t + 1)) :=
        abs_congr hrec_t
      have h2 : QRat.abs (QRat.ofNat p * η t - QRat.ofNat q * η (t + 1)) ≤
                QRat.abs (QRat.ofNat p * η t) + QRat.abs (QRat.ofNat q * η (t + 1)) :=
        abs_sub_le _ _
      have h3 : QRat.abs (QRat.ofNat p * η t) ≈ QRat.ofNat p * QRat.abs (η t) :=
        eqv_trans (abs_mul _ _) (mul_congr (abs_of_nonneg (le_of_lt hp_pos)) (eqv_refl _))
      have h4 : QRat.abs (QRat.ofNat q * η (t + 1)) ≈ QRat.ofNat q * QRat.abs (η (t + 1)) :=
        eqv_trans (abs_mul _ _) (mul_congr (abs_of_nonneg (le_of_lt hq_pos)) (eqv_refl _))
      have h5 : QRat.ofNat p * QRat.abs (η t) < QRat.ofNat p * (1 / QRat.ofNat (p + q)) :=
        mul_lt_mul_of_pos_left hst hp_pos
      have h6 : QRat.ofNat q * QRat.abs (η (t + 1)) < QRat.ofNat q * (1 / QRat.ofNat (p + q)) :=
        mul_lt_mul_of_pos_left hst1 hq_pos
      have h7 : QRat.ofNat p * (1 / QRat.ofNat (p + q)) + QRat.ofNat q * (1 / QRat.ofNat (p + q)) ≈ 1 := by
        have ha := eqv_symm (add_mul (QRat.ofNat p) (QRat.ofNat q) (1 / QRat.ofNat (p + q)))
        have hb := mul_congr (eqv_symm (ofNat_add p q)) (eqv_refl (1 / QRat.ofNat (p + q)))
        have hc := mul_div_assoc (QRat.ofNat (p + q)) 1 (QRat.ofNat (p + q))
        have hd := div_congr (mul_one (QRat.ofNat (p + q))) (eqv_refl _) hpq_pos
        exact eqv_trans ha (eqv_trans hb (eqv_trans hc (eqv_trans hd (div_self_pos hpq_pos))))
      exact lt_of_le_of_lt (le_of_eqv h1)
        (lt_of_le_of_lt h2
          (lt_of_lt_of_le ((eqv_lt_iff (eqv_symm (add_congr h3 h4)) (eqv_refl _)).mp (add_lt_add h5 h6))
            (le_of_eqv h7)))
    -- Integer with |d| < 1 must be 0
    have hd0 : (q : Int) * n (t + 1) - (p : Int) * n t = 0 := by
      change ((((q : Int) * n (t + 1) - (p : Int) * n t).natAbs : Int)) * 1 < 1 * 1 at habs_lt1
      omega
    have hn_eq : (q : Int) * n (t + 1) = (p : Int) * n t := by omega
    -- Deduce η (t + 1) ≈ (p / q) * η t
    have hη_eq : η (t + 1) ≈ (QRat.ofNat p / QRat.ofNat q) * η t := by
      have hzero : QRat.ofNat p * η t - QRat.ofNat q * η (t + 1) ≈ 0 := by
        have h0 : QRat.ofInt ((q : Int) * n (t + 1) - (p : Int) * n t) ≈ 0 := by
          rw [hd0]; decide
        exact eqv_trans (eqv_symm hrec_t) h0
      have hqη : QRat.ofNat q * η (t + 1) ≈ QRat.ofNat p * η t := by
        unfold eqv at hzero ⊢
        simp only [sub_num, sub_den, mul_num, mul_den, ofNat_num, ofNat_den, Int.natCast_mul] at hzero ⊢
        dsimp only [OfNat.ofNat, QRat.ofNat] at hzero
        grind
      have h1 : η (t + 1) ≈ (QRat.ofNat q * η (t + 1)) / QRat.ofNat q :=
        eqv_symm (mul_div_cancel_left_pos hq_pos)
      have h2 : (QRat.ofNat q * η (t + 1)) / QRat.ofNat q ≈ (QRat.ofNat p * η t) / QRat.ofNat q :=
        div_congr hqη (eqv_refl _) hq_pos
      have h3 : (QRat.ofNat p * η t) / QRat.ofNat q ≈ (QRat.ofNat p / QRat.ofNat q) * η t := by
        have ha : (QRat.ofNat p * η t) / QRat.ofNat q ≈ (η t * QRat.ofNat p) / QRat.ofNat q :=
          div_congr (mul_comm _ _) (eqv_refl _) hq_pos
        have hb : (η t * QRat.ofNat p) / QRat.ofNat q ≈ η t * (QRat.ofNat p / QRat.ofNat q) :=
          eqv_symm (mul_div_assoc _ _ _)
        exact eqv_trans ha (eqv_trans hb (mul_comm _ _))
      exact eqv_trans h1 (eqv_trans h2 h3)
    exact ⟨hn_eq, hη_eq⟩
  -- Part 2: induction on k = t1 - t0
  have hind : ∀ k : Nat, t0 + k ≤ t1 →
      η (t0 + k) ≈ (QRat.ofNat p / QRat.ofNat q) ^ k * η t0 := by
    intro k hk
    induction k with
    | zero =>
      exact eqv_symm (eqv_trans (mul_congr (pow_zero _) (eqv_refl _)) (one_mul _))
    | succ k ih =>
      have hk_step := (hstep (t0 + k) (by omega) (by omega)).2
      have hk_ih := ih (by omega)
      have h1 : η (t0 + k + 1) ≈ (QRat.ofNat p / QRat.ofNat q) * ((QRat.ofNat p / QRat.ofNat q) ^ k * η t0) :=
        eqv_trans hk_step (mul_congr (eqv_refl _) hk_ih)
      have h2 : (QRat.ofNat p / QRat.ofNat q) * ((QRat.ofNat p / QRat.ofNat q) ^ k * η t0) ≈
                (QRat.ofNat p / QRat.ofNat q) ^ (k + 1) * η t0 :=
        eqv_trans (eqv_symm (mul_assoc _ _ _))
          (mul_congr (eqv_trans (mul_comm _ _) (eqv_symm (pow_succ _ k))) (eqv_refl _))
      exact eqv_trans h1 h2
  have hη_t1 : η t1 ≈ (QRat.ofNat p / QRat.ofNat q) ^ (t1 - t0) * η t0 := by
    have heq : t0 + (t1 - t0) = t1 := by omega
    have h := hind (t1 - t0) (by omega)
    rwa [heq] at h
  -- Part 3: exact integer bound p^(t1 - t0) < q^t1
  have hint_bound : p ^ (t1 - t0) < q ^ t1 := by
    have hratio_pos : (0 : QRat) < QRat.ofNat p / QRat.ofNat q := div_pos_of_pos hp_pos hq_pos
    have hpow_pos : (0 : QRat) < (QRat.ofNat p / QRat.ofNat q) ^ (t1 - t0) :=
      pow_pos hratio_pos (t1 - t0)
    have hchain_le :
        (QRat.ofNat p / QRat.ofNat q) ^ (t1 - t0) * (1 / (QRat.ofNat q ^ (t0 + 1))) ≤
        QRat.abs (η t1) := by
      have h1 := mul_le_mul_of_nonneg_left h_lb (le_of_lt hpow_pos)
      have h2 : (QRat.ofNat p / QRat.ofNat q) ^ (t1 - t0) * QRat.abs (η t0) ≈
                QRat.abs (η t1) := by
        have ha : QRat.abs ((QRat.ofNat p / QRat.ofNat q) ^ (t1 - t0)) ≈
                  (QRat.ofNat p / QRat.ofNat q) ^ (t1 - t0) :=
          abs_of_nonneg (le_of_lt hpow_pos)
        exact eqv_trans (mul_congr (eqv_symm ha) (eqv_refl _))
          (eqv_trans (eqv_symm (abs_mul _ _)) (abs_congr (eqv_symm hη_t1)))
      exact le_trans h1 (le_of_eqv h2)
    have hlt :
        (QRat.ofNat p / QRat.ofNat q) ^ (t1 - t0) * (1 / (QRat.ofNat q ^ (t0 + 1))) <
        1 / QRat.ofNat (p + q) :=
      lt_of_le_of_lt hchain_le (h_small t1 ht (Nat.le_refl t1))
    -- Simplify LHS to p^(t1-t0) / q^(t1+1)
    have hqpow1 : (0 : QRat) < QRat.ofNat q ^ (t1 - t0) := pow_pos hq_pos (t1 - t0)
    have hqpow2 : (0 : QRat) < QRat.ofNat q ^ (t0 + 1) := pow_pos hq_pos (t0 + 1)
    have hqpow_tot : (0 : QRat) < QRat.ofNat q ^ (t1 + 1) := pow_pos hq_pos (t1 + 1)
    have hlhs_eqv :
        (QRat.ofNat p / QRat.ofNat q) ^ (t1 - t0) * (1 / (QRat.ofNat q ^ (t0 + 1))) ≈
        (QRat.ofNat p ^ (t1 - t0)) / (QRat.ofNat q ^ (t1 + 1)) := by
      have h1 := mul_congr (div_pow_pos (a := QRat.ofNat p) hq_pos (t1 - t0))
        (eqv_refl (1 / (QRat.ofNat q ^ (t0 + 1))))
      have h2 := div_mul_div_pos hqpow1 hqpow2 (a := QRat.ofNat p ^ (t1 - t0)) (c := (1 : QRat))
      have h3 : QRat.ofNat q ^ (t1 - t0) * QRat.ofNat q ^ (t0 + 1) ≈ QRat.ofNat q ^ (t1 + 1) := by
        have hexp : (t1 - t0) + (t0 + 1) = t1 + 1 := by omega
        rw [← hexp]
        exact eqv_symm (pow_add (QRat.ofNat q) (t1 - t0) (t0 + 1))
      exact eqv_trans h1 (eqv_trans h2 (div_congr (mul_one _) h3 (mul_pos hqpow1 hqpow2)))
    have hlt2 : (QRat.ofNat p ^ (t1 - t0)) / (QRat.ofNat q ^ (t1 + 1)) < 1 / QRat.ofNat (p + q) :=
      (eqv_lt_iff hlhs_eqv (eqv_refl _)).mp hlt
    rw [div_lt_iff hqpow_tot] at hlt2
    have hrhs_eqv : (1 / QRat.ofNat (p + q)) * (QRat.ofNat q ^ (t1 + 1)) ≈
                    (QRat.ofNat q ^ (t1 + 1)) / QRat.ofNat (p + q) :=
      eqv_trans (mul_comm _ _) (eqv_trans (mul_div_assoc _ _ _) (div_congr (mul_one _) (eqv_refl _) hpq_pos))
    have hlt3 : QRat.ofNat p ^ (t1 - t0) < (QRat.ofNat q ^ (t1 + 1)) / QRat.ofNat (p + q) :=
      lt_of_lt_of_le hlt2 (le_of_eqv hrhs_eqv)
    have hlt4 := mul_lt_mul_of_pos_right hlt3 hpq_pos
    have hpq_ne : ¬ (QRat.ofNat (p + q) ≈ 0) := by
      rw [eqv_zero_iff]; rw [zero_lt_iff] at hpq_pos; omega
    have hlt5 : QRat.ofNat p ^ (t1 - t0) * QRat.ofNat (p + q) < QRat.ofNat q ^ (t1 + 1) :=
      lt_of_lt_of_le hlt4 (le_of_eqv (div_mul_cancel hpq_ne))
    -- Extract exact Nat inequality: p^(t1-t0) * (p + q) < q^(t1+1) = q^t1 * q
    have hnat_lt : p ^ (t1 - t0) * (p + q) < q ^ (t1 + 1) := by
      change ((p : Int) ^ (t1 - t0) * ((p + q : Nat) : Int)) * ((1 ^ (t1 + 1) : Nat) : Int) <
             ((q : Int) ^ (t1 + 1)) * ((1 ^ (t1 - t0) * 1 : Nat) : Int) at hlt5
      simp only [Nat.one_pow, Nat.mul_one, Int.natCast_one, Int.mul_one] at hlt5
      have h1 : ((p ^ (t1 - t0) * (p + q) : Nat) : Int) < ((q ^ (t1 + 1) : Nat) : Int) := by
        simp only [Int.natCast_mul, Int.natCast_pow]; exact hlt5
      exact Int.ofNat_lt.mp h1
    have hq_le : p ^ (t1 - t0) * q < p ^ (t1 - t0) * (p + q) :=
      Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by omega))
    have hlt_q : p ^ (t1 - t0) * q < q ^ t1 * q := by
      rw [← Nat.pow_succ]; exact Nat.lt_trans hq_le hnat_lt
    exact Nat.lt_of_mul_lt_mul_right hlt_q
  exact ⟨hstep, hη_t1, hint_bound⟩

end PaperI
end AdelicTransfer
