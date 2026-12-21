import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.Round
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import AdelicTransfer.PaperI

/-!
# Paper I — Module 1: Exact Perron–Foster–Lyapunov Twisted Transfer Operator (`ComplexOp`)

End-to-end Mathlib formalization of Steps 1–4 of Paper I:
1. Exact Mahler `Z_{p/q}`-number definition, digit extraction, unit-interval uniqueness,
   exact cylinder validity tree `SigmaZ p q k`, and injective `q`-adic encoding `psiZMod p q k`.
2. Exact twisted transfer operator `M_op`, Perron eigenfunction `h(b) = b`, Perron-normalized
   Markov operator `P_op`, and the exact Fourier identity.
3. Universal Foster–Lyapunov drift, iterated drift, exact cardinality bounds for `SigmaZ p q k`,
   and uniform weighted-norm bound for arbitrary neutral blocks.
4. Phase-independent return diamonds at `b = 1/q` for both `q < p < 2q` (equal-weight 2-path
   cancellation) and `2q ≤ p < q^2` (full `D`-branch Dirichlet kernel), closed-form universal
   block contraction `1 - S/16`, disjoint good-block Fourier decay, and the exact Mahler `3/2`
   `p_2`-skipping specialization (`r_0 ≤ 962219 / 1000000`).
-/

namespace AdelicTransferMathlib
namespace PaperI

open scoped BigOperators
open Complex Real Set Finset

/-! ## Section 0: `QRat → ℝ` Bridge, Complex Characters `eC`, and Distance to Nearest Integer -/

/-- Canonical coercion from the pure-core exact rational type `AdelicTransfer.QRat` to `ℝ`. -/
noncomputable def qratToReal (x : AdelicTransfer.QRat) : ℝ :=
  (x.num : ℝ) / (x.den : ℝ)

lemma qratToReal_den_pos (x : AdelicTransfer.QRat) : (0 : ℝ) < (x.den : ℝ) :=
  Nat.cast_pos.mpr x.den_pos

lemma qratToReal_ofNat (n : ℕ) : qratToReal (AdelicTransfer.QRat.ofNat n) = (n : ℝ) := by
  simp [qratToReal, AdelicTransfer.QRat.ofNat]

lemma qratToReal_zero : qratToReal (0 : AdelicTransfer.QRat) = 0 := by
  change ((0 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 0; norm_num

lemma qratToReal_one : qratToReal (1 : AdelicTransfer.QRat) = 1 := by
  change ((1 : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = 1; norm_num

lemma qratToReal_lit (n : ℕ) :
    qratToReal (OfNat.ofNat n : AdelicTransfer.QRat) = (n : ℝ) := by
  change ((n : ℤ) : ℝ) / ((1 : ℕ) : ℝ) = (n : ℝ); simp

lemma qratToReal_ofInt (z : ℤ) : qratToReal (AdelicTransfer.QRat.ofInt z) = (z : ℝ) := by
  simp [qratToReal, AdelicTransfer.QRat.ofInt]

lemma qratToReal_eqv {x y : AdelicTransfer.QRat} (h : AdelicTransfer.QRat.eqv x y) :
    qratToReal x = qratToReal y := by
  unfold qratToReal
  rw [div_eq_div_iff (ne_of_gt (qratToReal_den_pos x)) (ne_of_gt (qratToReal_den_pos y))]
  have h' : ((x.num * (y.den : ℤ) : ℤ) : ℝ) = ((y.num * (x.den : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast h
  simpa [Int.cast_mul, Int.cast_natCast] using h'

lemma qratToReal_le {x y : AdelicTransfer.QRat} (h : x ≤ y) :
    qratToReal x ≤ qratToReal y := by
  unfold qratToReal
  rw [div_le_div_iff₀ (qratToReal_den_pos x) (qratToReal_den_pos y)]
  have h' : ((x.num * (y.den : ℤ) : ℤ) : ℝ) ≤ ((y.num * (x.den : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast h
  simpa [Int.cast_mul, Int.cast_natCast] using h'

lemma qratToReal_lt {x y : AdelicTransfer.QRat} (h : x < y) :
    qratToReal x < qratToReal y := by
  unfold qratToReal
  rw [div_lt_div_iff₀ (qratToReal_den_pos x) (qratToReal_den_pos y)]
  have h' : ((x.num * (y.den : ℤ) : ℤ) : ℝ) < ((y.num * (x.den : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast h
  simpa [Int.cast_mul, Int.cast_natCast] using h'

lemma qratToReal_add (x y : AdelicTransfer.QRat) :
    qratToReal (x + y) = qratToReal x + qratToReal y := by
  change (((x.num * (y.den : ℤ) + y.num * (x.den : ℤ) : ℤ) : ℝ) / ((x.den * y.den : ℕ) : ℝ)) =
    (x.num : ℝ) / (x.den : ℝ) + (y.num : ℝ) / (y.den : ℝ)
  have hx : (x.den : ℝ) ≠ 0 := ne_of_gt (qratToReal_den_pos x)
  have hy : (y.den : ℝ) ≠ 0 := ne_of_gt (qratToReal_den_pos y)
  push_cast
  field_simp [hx, hy]

lemma qratToReal_sub (x y : AdelicTransfer.QRat) :
    qratToReal (x - y) = qratToReal x - qratToReal y := by
  change (((x.num * (y.den : ℤ) - y.num * (x.den : ℤ) : ℤ) : ℝ) / ((x.den * y.den : ℕ) : ℝ)) =
    (x.num : ℝ) / (x.den : ℝ) - (y.num : ℝ) / (y.den : ℝ)
  have hx : (x.den : ℝ) ≠ 0 := ne_of_gt (qratToReal_den_pos x)
  have hy : (y.den : ℝ) ≠ 0 := ne_of_gt (qratToReal_den_pos y)
  push_cast
  field_simp [hx, hy]

lemma qratToReal_mul (x y : AdelicTransfer.QRat) :
    qratToReal (x * y) = qratToReal x * qratToReal y := by
  change (((x.num * y.num : ℤ) : ℝ) / ((x.den * y.den : ℕ) : ℝ)) =
    ((x.num : ℝ) / (x.den : ℝ)) * ((y.num : ℝ) / (y.den : ℝ))
  push_cast
  ring

lemma qratToReal_pow (x : AdelicTransfer.QRat) (n : ℕ) :
    qratToReal (x ^ n) = (qratToReal x) ^ n := by
  change (((x.num ^ n : ℤ) : ℝ) / ((x.den ^ n : ℕ) : ℝ)) = ((x.num : ℝ) / (x.den : ℝ)) ^ n
  push_cast
  rw [div_pow]

lemma qratToReal_inv (x : AdelicTransfer.QRat) :
    qratToReal (AdelicTransfer.QRat.inv x) = (qratToReal x)⁻¹ := by
  unfold AdelicTransfer.QRat.inv qratToReal
  split_ifs with h1 h2
  · have hnat : ((x.num.natAbs : ℕ) : ℝ) = (x.num : ℝ) := by
      have h' : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg (le_of_lt h1)
      rw [← Int.cast_natCast (R := ℝ), h']
    simp [hnat, inv_div]
  · have hnat : ((x.num.natAbs : ℕ) : ℝ) = -(x.num : ℝ) := by
      have h' : (x.num.natAbs : ℤ) = -x.num := Int.ofNat_natAbs_of_nonpos (le_of_lt h2)
      rw [← Int.cast_natCast (R := ℝ), h']
      push_cast; rfl
    simp [hnat, inv_div, div_neg, neg_div]
  · have h0 : x.num = 0 := by omega
    simp [h0]

lemma qratToReal_div (x y : AdelicTransfer.QRat) :
    qratToReal (x / y) = qratToReal x / qratToReal y := by
  change qratToReal (x * AdelicTransfer.QRat.inv y) = qratToReal x / qratToReal y
  rw [qratToReal_mul, qratToReal_inv, div_eq_mul_inv]

lemma qratToReal_abs (x : AdelicTransfer.QRat) :
    qratToReal (AdelicTransfer.QRat.abs x) = |qratToReal x| := by
  unfold AdelicTransfer.QRat.abs qratToReal
  rw [abs_div, abs_of_pos (qratToReal_den_pos x)]
  congr 1
  rw [← Int.cast_abs, Int.abs_eq_natAbs]

/-- Additive character `e(u) = exp(2π i u)`. -/
noncomputable def eC (u : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * u : ℝ) * Complex.I)

lemma eC_zero : eC 0 = 1 := by
  simp [eC]

lemma eC_add (u v : ℝ) : eC (u + v) = eC u * eC v := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eC_neg (u : ℝ) : eC (-u) = (eC u)⁻¹ := by
  unfold eC
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

lemma eC_sub (u v : ℝ) : eC (u - v) = eC u * (eC v)⁻¹ := by
  rw [sub_eq_add_neg, eC_add, eC_neg]

lemma eC_conj (u : ℝ) : starRingEnd ℂ (eC u) = eC (-u) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

lemma eC_norm (u : ℝ) : ‖eC u‖ = 1 := by
  unfold eC
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * u)

lemma eC_int (n : ℤ) : eC (n : ℝ) = 1 := by
  unfold eC
  rw [Complex.exp_eq_one_iff]
  refine ⟨n, ?_⟩
  push_cast
  ring

lemma eC_add_int (u : ℝ) (n : ℤ) : eC (u + (n : ℝ)) = eC u := by
  rw [eC_add, eC_int, mul_one]

lemma eC_nat_mul (d : ℕ) (u : ℝ) : eC ((d : ℝ) * u) = (eC u) ^ d := by
  induction d with
  | zero => simp [eC_zero]
  | succ d ih =>
    rw [Nat.cast_succ, add_mul, one_mul, eC_add, ih, pow_succ]

lemma eC_eq_one_iff (u : ℝ) : eC u = 1 ↔ ∃ n : ℤ, u = (n : ℝ) := by
  unfold eC
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : ((u : ℂ) - (n : ℂ)) * ((2 * Real.pi : ℂ) * Complex.I) = 0 := by
      calc ((u : ℂ) - (n : ℂ)) * ((2 * Real.pi : ℂ) * Complex.I)
          = ((2 * Real.pi * u : ℝ) * Complex.I) - (n : ℂ) * (2 * Real.pi * Complex.I) := by
              push_cast; ring
        _ = 0 := sub_eq_zero.mpr hn
    have hsub : (u : ℂ) - (n : ℂ) = 0 := (mul_eq_zero.mp hmul).resolve_right hpi
    have hceq : (u : ℂ) = (n : ℂ) := sub_eq_zero.mp hsub
    exact_mod_cast hceq
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    ring

lemma norm_one_add_eC (θ : ℝ) : ‖(1 : ℂ) + eC θ‖ = 2 * |Real.cos (Real.pi * θ)| := by
  have hfac : (1 : ℂ) + eC θ =
      eC (θ / 2) * (Complex.exp (-(Real.pi * θ : ℝ) * Complex.I) +
                    Complex.exp ((Real.pi * θ : ℝ) * Complex.I)) := by
    unfold eC
    rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : ((2 * Real.pi * (θ / 2) : ℝ) * Complex.I + -(Real.pi * θ : ℝ) * Complex.I) = 0 := by
      push_cast; ring
    have h2 : ((2 * Real.pi * (θ / 2) : ℝ) * Complex.I + (Real.pi * θ : ℝ) * Complex.I) =
              (2 * Real.pi * θ : ℝ) * Complex.I := by
      push_cast; ring
    rw [h1, h2, Complex.exp_zero]
  have hcos : Complex.exp (-(Real.pi * θ : ℝ) * Complex.I) +
              Complex.exp ((Real.pi * θ : ℝ) * Complex.I) =
              ((2 * Real.cos (Real.pi * θ) : ℝ) : ℂ) := by
    have h1 : ((2 * Real.cos (Real.pi * θ) : ℝ) : ℂ) = 2 * Complex.cos ((Real.pi * θ : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_cos]; norm_num
    rw [h1, Complex.cos]
    have hneg : -((Real.pi * θ : ℝ) : ℂ) * Complex.I = -(((Real.pi * θ : ℝ) : ℂ) * Complex.I) := by ring
    rw [hneg]
    ring
  rw [hfac, hcos, norm_mul, eC_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma norm_eC_sub_one (θ : ℝ) : ‖eC θ - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
  have hfac : eC θ - 1 =
      eC (θ / 2) * (Complex.exp ((Real.pi * θ : ℝ) * Complex.I) -
                    Complex.exp (-(Real.pi * θ : ℝ) * Complex.I)) := by
    unfold eC
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : ((2 * Real.pi * (θ / 2) : ℝ) * Complex.I + (Real.pi * θ : ℝ) * Complex.I) =
              (2 * Real.pi * θ : ℝ) * Complex.I := by
      push_cast; ring
    have h2 : ((2 * Real.pi * (θ / 2) : ℝ) * Complex.I + -(Real.pi * θ : ℝ) * Complex.I) = 0 := by
      push_cast; ring
    rw [h1, h2, Complex.exp_zero]
  have hsin : Complex.exp ((Real.pi * θ : ℝ) * Complex.I) -
              Complex.exp (-(Real.pi * θ : ℝ) * Complex.I) =
              ((2 * Real.sin (Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
    have h1 : ((2 * Real.sin (Real.pi * θ) : ℝ) : ℂ) = 2 * Complex.sin ((Real.pi * θ : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_sin]; norm_num
    rw [h1, Complex.sin]
    have hneg : -((Real.pi * θ : ℝ) : ℂ) * Complex.I = -(((Real.pi * θ : ℝ) : ℂ) * Complex.I) := by ring
    rw [hneg]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    field_simp [Complex.I_ne_zero]
    linear_combination (Complex.exp (↑(Real.pi * θ) * Complex.I) -
      Complex.exp (-(↑(Real.pi * θ) * Complex.I))) * hI2
  rw [hfac, hsin, norm_mul, norm_mul, eC_norm, one_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma norm_geom_eC (D : ℕ) (θ : ℝ) (h : eC θ ≠ 1) :
    ‖∑ d ∈ Finset.range D, eC ((d : ℝ) * θ)‖ =
      |Real.sin (Real.pi * (D : ℝ) * θ)| / |Real.sin (Real.pi * θ)| := by
  have hsum : (∑ d ∈ Finset.range D, eC ((d : ℝ) * θ)) = (eC ((D : ℝ) * θ) - 1) / (eC θ - 1) := by
    have h1 : (∑ d ∈ Finset.range D, eC ((d : ℝ) * θ)) = ∑ d ∈ Finset.range D, (eC θ) ^ d := by
      refine Finset.sum_congr rfl fun d _ => eC_nat_mul d θ
    rw [h1, geom_sum_eq h, eC_nat_mul]
  rw [hsum, norm_div, norm_eC_sub_one ((D : ℝ) * θ), norm_eC_sub_one θ]
  have hrew : Real.pi * ((D : ℝ) * θ) = Real.pi * (D : ℝ) * θ := by ring
  rw [hrew]
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [mul_div_mul_left _ _ h2]

/-- Distance to the nearest integer `‖u‖_𝕋 = |u - round u|`. -/
noncomputable def distInt (u : ℝ) : ℝ := |u - (round u : ℝ)|

lemma distInt_nonneg (u : ℝ) : 0 ≤ distInt u := abs_nonneg _

lemma distInt_le_half (u : ℝ) : distInt u ≤ 1 / 2 := abs_sub_round u

lemma distInt_le_abs_sub (u : ℝ) (z : ℤ) : distInt u ≤ |u - (z : ℝ)| := round_le u z

lemma abs_cos_pi_eq_cos_pi_distInt (u : ℝ) :
    |Real.cos (Real.pi * u)| = Real.cos (Real.pi * distInt u) := by
  set n : ℤ := round u
  have hu : Real.pi * u = Real.pi * (u - (n : ℝ)) + (n : ℝ) * Real.pi := by ring
  rw [hu, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hle : |u - (n : ℝ)| ≤ 1 / 2 := abs_sub_round u
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi * (u - (n : ℝ))) := by
    apply Real.cos_nonneg_of_mem_Icc
    have hpi : 0 < Real.pi := Real.pi_pos
    have h1 : -(1 / 2 : ℝ) ≤ u - (n : ℝ) ∧ u - (n : ℝ) ≤ 1 / 2 := abs_le.mp hle
    constructor <;> nlinarith
  rw [abs_of_nonneg hcos_nonneg]
  unfold distInt
  rcases le_or_gt 0 (u - (n : ℝ)) with h0 | h0
  · rw [abs_of_nonneg h0]
  · rw [abs_of_neg h0, mul_neg, Real.cos_neg]

lemma abs_sin_pi_eq_sin_pi_distInt (u : ℝ) :
    |Real.sin (Real.pi * u)| = Real.sin (Real.pi * distInt u) := by
  set n : ℤ := round u
  have hu : Real.pi * u = Real.pi * (u - (n : ℝ)) + (n : ℝ) * Real.pi := by ring
  rw [hu, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hle : |u - (n : ℝ)| ≤ 1 / 2 := abs_sub_round u
  unfold distInt
  rcases le_or_gt 0 (u - (n : ℝ)) with h0 | h0
  · rw [abs_of_nonneg h0]
    apply abs_of_nonneg
    apply Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h0)
    have : u - (n : ℝ) ≤ 1 / 2 := (abs_le.mp hle).2
    nlinarith [Real.pi_pos]
  · rw [abs_of_neg h0]
    have hsin_pos : 0 ≤ Real.sin (Real.pi * -(u - (n : ℝ))) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (by linarith))
      have : -(1 / 2 : ℝ) ≤ u - (n : ℝ) := (abs_le.mp hle).1
      nlinarith [Real.pi_pos]
    rw [mul_neg, Real.sin_neg] at hsin_pos
    rw [abs_of_nonpos (by linarith), mul_neg, Real.sin_neg]

lemma abs_sin_pi_nat_mul_eq (D : ℕ) (u : ℝ) :
    |Real.sin (Real.pi * (D : ℝ) * u)| = |Real.sin (Real.pi * (D : ℝ) * distInt u)| := by
  set n : ℤ := round u
  have hu : Real.pi * (D : ℝ) * u =
      Real.pi * (D : ℝ) * (u - (n : ℝ)) + ((D * n : ℤ) : ℝ) * Real.pi := by
    push_cast; ring
  rw [hu, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  unfold distInt
  rcases le_or_gt 0 (u - (n : ℝ)) with h0 | h0
  · rw [abs_of_nonneg h0]
  · rw [abs_of_neg h0, mul_neg, Real.sin_neg, abs_neg]

/-- Additive character on `ZMod (q ^ k)`: `e(r * x / q^k)`. -/
noncomputable def charZMod (q k : ℕ) (r x : ZMod (q ^ k)) : ℂ :=
  eC (((r.val : ℝ) * (x.val : ℝ)) / ((q ^ k : ℕ) : ℝ))

lemma charZMod_eq_mul_val {q k : ℕ} (hq : 1 ≤ q) (r x : ZMod (q ^ k)) :
    charZMod q k r x = eC (((r * x).val : ℝ) / ((q ^ k : ℕ) : ℝ)) := by
  unfold charZMod
  have hMpos : 0 < q ^ k := Nat.pow_pos (by omega)
  have hMne : ((q ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hMpos)
  have : NeZero (q ^ k) := ⟨ne_of_gt hMpos⟩
  have hval : (r * x).val = (r.val * x.val) % (q ^ k) := ZMod.val_mul r x
  have hdiv := Nat.div_add_mod (r.val * x.val) (q ^ k)
  set m : ℕ := (r.val * x.val) / (q ^ k)
  have hreal : ((r.val : ℝ) * (x.val : ℝ)) / ((q ^ k : ℕ) : ℝ) =
      (((r * x).val : ℝ) / ((q ^ k : ℕ) : ℝ)) + ((m : ℤ) : ℝ) := by
    have hdivR : ((q ^ k : ℕ) : ℝ) * (m : ℝ) + ((r * x).val : ℝ) = (r.val : ℝ) * (x.val : ℝ) := by
      rw [hval]
      exact_mod_cast hdiv
    rw [Int.cast_natCast]
    field_simp [hMne]
    linarith
  rw [hreal, eC_add_int]

lemma charZMod_natCast {q k : ℕ} (hq : 1 ≤ q) (r : ZMod (q ^ k)) (a : ℕ) :
    charZMod q k r (a : ZMod (q ^ k)) = eC (((r.val : ℝ) * (a : ℝ)) / ((q ^ k : ℕ) : ℝ)) := by
  unfold charZMod
  have hMpos : 0 < q ^ k := Nat.pow_pos (by omega)
  have hMne : ((q ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hMpos)
  rw [ZMod.val_natCast]
  have hdiv := Nat.div_add_mod a (q ^ k)
  set m : ℕ := a / (q ^ k)
  have hreal : ((r.val : ℝ) * (a : ℝ)) / ((q ^ k : ℕ) : ℝ) =
      ((r.val : ℝ) * ((a % q ^ k : ℕ) : ℝ)) / ((q ^ k : ℕ) : ℝ) + (((r.val * m : ℕ) : ℤ) : ℝ) := by
    have hdivR : (q ^ k : ℝ) * (m : ℝ) + ((a % q ^ k : ℕ) : ℝ) = (a : ℝ) := by
      exact_mod_cast hdiv
    push_cast
    field_simp [hMne]
    nlinarith
  rw [hreal, eC_add_int]

lemma charZMod_add {q k : ℕ} (hq : 1 ≤ q) (r x y : ZMod (q ^ k)) :
    charZMod q k r (x + y) = charZMod q k r x * charZMod q k r y := by
  have hMpos : 0 < q ^ k := Nat.pow_pos (by omega)
  have hMne : ((q ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hMpos)
  have : NeZero (q ^ k) := ⟨ne_of_gt hMpos⟩
  have hxy : x + y = ((x.val + y.val : ℕ) : ZMod (q ^ k)) := by
    simp
  rw [hxy, charZMod_natCast hq]
  unfold charZMod
  rw [← eC_add]
  congr 1
  push_cast
  ring

lemma charZMod_zero {q k : ℕ} (r : ZMod (q ^ k)) : charZMod q k r 0 = 1 := by
  simp [charZMod, eC_zero]

lemma charZMod_zero_left {q k : ℕ} (x : ZMod (q ^ k)) : charZMod q k 0 x = 1 := by
  simp [charZMod, eC_zero]

lemma charZMod_comm (q k : ℕ) (r x : ZMod (q ^ k)) :
    charZMod q k r x = charZMod q k x r := by
  unfold charZMod
  rw [mul_comm]

lemma charZMod_neg {q k : ℕ} (hq : 1 ≤ q) (r x : ZMod (q ^ k)) :
    charZMod q k r (-x) = starRingEnd ℂ (charZMod q k r x) := by
  have h1 : charZMod q k r x * charZMod q k r (-x) = 1 := by
    rw [← charZMod_add hq, add_neg_cancel, charZMod_zero]
  have h2 : charZMod q k r x * starRingEnd ℂ (charZMod q k r x) = 1 := by
    unfold charZMod
    rw [eC_conj, ← eC_add, add_neg_cancel, eC_zero]
  have hne : charZMod q k r x ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

lemma charZMod_sub {q k : ℕ} (hq : 1 ≤ q) (r x y : ZMod (q ^ k)) :
    charZMod q k r (x - y) = charZMod q k r x * starRingEnd ℂ (charZMod q k r y) := by
  rw [sub_eq_add_neg, charZMod_add hq, charZMod_neg hq]

lemma charZMod_norm (q k : ℕ) (r x : ZMod (q ^ k)) : ‖charZMod q k r x‖ = 1 :=
  eC_norm _

lemma charZMod_sum {ι : Type*} {q k : ℕ} (hq : 1 ≤ q) (r : ZMod (q ^ k))
    (s : Finset ι) (f : ι → ZMod (q ^ k)) :
    charZMod q k r (∑ i ∈ s, f i) = ∏ i ∈ s, charZMod q k r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [charZMod_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, charZMod_add hq, ih]

/-! ## Section 1: Exact Mahler `Z_{p/q}`-Numbers, Cylinder Tree `SigmaZ`, and `q`-adic Encoding -/

/-- Exact Mahler `Z_{p/q}`-number predicate: `ξ > 0` and `{ξ (p/q)^n} < 1/q` for all `n ≥ 0`. -/
def IsZNumber (p q : ℕ) (ξ : ℝ) : Prop :=
  0 < ξ ∧ ∀ n : ℕ, Int.fract (ξ * ((p : ℝ) / (q : ℝ)) ^ n) < 1 / (q : ℝ)

/-- The set of `Z_{p/q}`-numbers strictly below `X`. -/
def ZSet (p q : ℕ) (X : ℝ) : Set ℝ :=
  {ξ : ℝ | ξ < X ∧ IsZNumber p q ξ}

/-- Maximum digit `D = ⌊p / q⌋ ∈ {1, ..., q - 1}`. -/
def D_pq (p q : ℕ) : ℕ := p / q

lemma cast_q_pos {q : ℕ} (hq : 2 ≤ q) : (0 : ℝ) < (q : ℝ) := by
  exact_mod_cast (by omega : 0 < q)

lemma cast_p_pos {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) : (0 : ℝ) < (p : ℝ) := by
  exact_mod_cast (by omega : 0 < p)

lemma D_pq_bounds {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2) (hcop : Nat.Coprime p q) :
    1 ≤ D_pq p q ∧ D_pq p q < q ∧ q * D_pq p q < p ∧ p < q * (D_pq p q + 1) := by
  unfold D_pq
  have hqpos : 0 < q := by omega
  have h1 : 1 ≤ p / q := Nat.div_pos (le_of_lt hqp) hqpos
  have h2 : p / q < q := (Nat.div_lt_iff_lt_mul hqpos).mpr (by simpa [sq] using hpq2)
  have hmod_ne : p % q ≠ 0 := by
    intro h0
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero h0
    have hg : q ∣ Nat.gcd p q := Nat.dvd_gcd hdvd (dvd_refl q)
    rw [hcop.gcd_eq_one] at hg
    have := Nat.le_of_dvd (by omega) hg
    omega
  have hdiv := Nat.div_add_mod p q
  have hmod_lt : p % q < q := Nat.mod_lt p hqpos
  have hmul : q * (p / q + 1) = q * (p / q) + q := by ring
  refine ⟨h1, h2, by omega, by omega⟩

/-- Integer part `x_n = ⌊ξ (p/q)^n⌋₊`. -/
noncomputable def zFloor (p q : ℕ) (ξ : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (ξ * ((p : ℝ) / (q : ℝ)) ^ n)

/-- Fractional part `θ_n = {ξ (p/q)^n}`. -/
noncomputable def zFract (p q : ℕ) (ξ : ℝ) (n : ℕ) : ℝ :=
  Int.fract (ξ * ((p : ℝ) / (q : ℝ)) ^ n)

/-- Extracted digit `ε_n = ⌊p θ_n⌋₊`. -/
noncomputable def zDigit (p q : ℕ) (ξ : ℝ) (n : ℕ) : ℕ :=
  Nat.floor ((p : ℝ) * zFract p q ξ n)

lemma zFloor_add_zFract {p q : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (n : ℕ) :
    (zFloor p q ξ n : ℝ) + zFract p q ξ n = ξ * ((p : ℝ) / (q : ℝ)) ^ n := by
  have hnonneg : 0 ≤ ξ * ((p : ℝ) / (q : ℝ)) ^ n := by
    positivity
  unfold zFloor zFract Int.fract
  have hcast : ((Nat.floor (ξ * ((p : ℝ) / (q : ℝ)) ^ n) : ℕ) : ℝ) =
      ((Int.floor (ξ * ((p : ℝ) / (q : ℝ)) ^ n) : ℤ) : ℝ) := by
    exact_mod_cast (Int.natCast_floor_eq_floor hnonneg)
  rw [hcast]
  ring

lemma zDigit_spec {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2) (hcop : Nat.Coprime p q)
    {ξ : ℝ} (hξ : IsZNumber p q ξ) (n : ℕ) :
    (q : ℤ) * (zFloor p q ξ (n + 1) : ℤ) - (p : ℤ) * (zFloor p q ξ n : ℤ) = (zDigit p q ξ n : ℤ) ∧
    zDigit p q ξ n ≤ D_pq p q ∧
    zFract p q ξ (n + 1) = ((p : ℝ) * zFract p q ξ n - (zDigit p q ξ n : ℝ)) / (q : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have hppos : (0 : ℝ) < (p : ℝ) := cast_p_pos hq hqp
  have h1 := zFloor_add_zFract (p := p) (q := q) hξ.1 n
  have h2 := zFloor_add_zFract (p := p) (q := q) hξ.1 (n + 1)
  have hrel : (q : ℝ) * ((zFloor p q ξ (n + 1) : ℝ) + zFract p q ξ (n + 1)) =
      (p : ℝ) * ((zFloor p q ξ n : ℝ) + zFract p q ξ n) := by
    rw [h1, h2, pow_succ]
    field_simp [ne_of_gt hqpos]
  set d : ℤ := (q : ℤ) * (zFloor p q ξ (n + 1) : ℤ) - (p : ℤ) * (zFloor p q ξ n : ℤ)
  have hd_real : (d : ℝ) = (p : ℝ) * zFract p q ξ n - (q : ℝ) * zFract p q ξ (n + 1) := by
    push_cast [d]; linarith
  have hθn_nn : 0 ≤ zFract p q ξ n := Int.fract_nonneg _
  have hθn_lt : zFract p q ξ n < 1 / (q : ℝ) := hξ.2 n
  have hθn1_nn : 0 ≤ zFract p q ξ (n + 1) := Int.fract_nonneg _
  have hθn1_lt : zFract p q ξ (n + 1) < 1 / (q : ℝ) := hξ.2 (n + 1)
  have hqθn1_lt : (q : ℝ) * zFract p q ξ (n + 1) < 1 := by
    have := mul_lt_mul_of_pos_left hθn1_lt hqpos
    rwa [mul_one_div_cancel (ne_of_gt hqpos)] at this
  have hqθn1_nn : 0 ≤ (q : ℝ) * zFract p q ξ (n + 1) := mul_nonneg hqpos.le hθn1_nn
  have hd_gt : (p : ℝ) * zFract p q ξ n - 1 < (d : ℝ) := by linarith
  have hd_le : (d : ℝ) ≤ (p : ℝ) * zFract p q ξ n := by linarith
  have hd_nonneg : 0 ≤ d := by
    have hgt_neg1 : (-1 : ℝ) < (d : ℝ) := by nlinarith
    have : (-1 : ℤ) < d := by exact_mod_cast hgt_neg1
    omega
  have hd_eq_digit : d = (zDigit p q ξ n : ℤ) := by
    have hfloor : Int.floor ((p : ℝ) * zFract p q ξ n) = d := by
      rw [Int.floor_eq_iff]
      exact ⟨hd_le, by linarith⟩
    have hnat : (zDigit p q ξ n : ℤ) = Int.floor ((p : ℝ) * zFract p q ξ n) := by
      unfold zDigit
      exact Int.natCast_floor_eq_floor (mul_nonneg hppos.le hθn_nn)
    omega
  have hdigit_le : zDigit p q ξ n ≤ D_pq p q := by
    have hlt_D1 : ((zDigit p q ξ n : ℕ) : ℝ) < (D_pq p q + 1 : ℕ) := by
      have hDb := (D_pq_bounds hq hqp hpq2 hcop).2.2.2
      have hDbR : (p : ℝ) < (q : ℝ) * ((D_pq p q + 1 : ℕ) : ℝ) := by exact_mod_cast hDb
      have hpθ_lt : (p : ℝ) * zFract p q ξ n < ((D_pq p q + 1 : ℕ) : ℝ) := by
        have hlt1 : (p : ℝ) * zFract p q ξ n < (p : ℝ) * (1 / (q : ℝ)) :=
          mul_lt_mul_of_pos_left hθn_lt hppos
        have hlt2 : (p : ℝ) * (1 / (q : ℝ)) < ((D_pq p q + 1 : ℕ) : ℝ) := by
          rw [mul_one_div, div_lt_iff₀ hqpos]
          linarith
        exact lt_trans hlt1 hlt2
      have hle_pθ : (zDigit p q ξ n : ℝ) ≤ (p : ℝ) * zFract p q ξ n :=
        Nat.floor_le (mul_nonneg hppos.le hθn_nn)
      exact lt_of_le_of_lt hle_pθ hpθ_lt
    have hnat_lt : zDigit p q ξ n < D_pq p q + 1 := by exact_mod_cast hlt_D1
    omega
  have hfract_succ : zFract p q ξ (n + 1) =
      ((p : ℝ) * zFract p q ξ n - (zDigit p q ξ n : ℝ)) / (q : ℝ) := by
    rw [eq_div_iff (ne_of_gt hqpos)]
    have : (d : ℝ) = (zDigit p q ξ n : ℝ) := by exact_mod_cast hd_eq_digit
    linarith
  exact ⟨hd_eq_digit, hdigit_le, hfract_succ⟩

/-- **Unit-Interval Uniqueness**: at most one `Z_{p/q}`-number lies in each unit interval `[m, m+1)`. -/
theorem zNumber_unique_in_unit_interval {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p)
    (hpq2 : p < q ^ 2) (hcop : Nat.Coprime p q)
    {ξ ξ' : ℝ} (hξ : IsZNumber p q ξ) (hξ' : IsZNumber p q ξ')
    (hfloor : Int.floor ξ = Int.floor ξ') : ξ = ξ' := by
  have hDlt : D_pq p q < q := (D_pq_bounds hq hqp hpq2 hcop).2.1
  have hfloors : ∀ n : ℕ, zFloor p q ξ n = zFloor p q ξ' n := by
    intro n
    induction n with
    | zero =>
      unfold zFloor
      simp only [pow_zero, mul_one]
      have h1 : (Nat.floor ξ : ℤ) = Int.floor ξ := Int.natCast_floor_eq_floor hξ.1.le
      have h2 : (Nat.floor ξ' : ℤ) = Int.floor ξ' := Int.natCast_floor_eq_floor hξ'.1.le
      omega
    | succ n ih =>
      have hs := zDigit_spec hq hqp hpq2 hcop hξ n
      have hs' := zDigit_spec hq hqp hpq2 hcop hξ' n
      have hdiff : (q : ℤ) * ((zFloor p q ξ (n + 1) : ℤ) - (zFloor p q ξ' (n + 1) : ℤ)) =
          (zDigit p q ξ n : ℤ) - (zDigit p q ξ' n : ℤ) := by
        rw [ih] at hs
        linarith [hs.1, hs'.1]
      have hdig1 : zDigit p q ξ n < q := lt_of_le_of_lt hs.2.1 hDlt
      have hdig2 : zDigit p q ξ' n < q := lt_of_le_of_lt hs'.2.1 hDlt
      have hzero : (zFloor p q ξ (n + 1) : ℤ) - (zFloor p q ξ' (n + 1) : ℤ) = 0 := by
        by_contra hne
        have hq1 : (zDigit p q ξ n : ℤ) < (q : ℤ) := by exact_mod_cast hdig1
        have hq2 : (zDigit p q ξ' n : ℤ) < (q : ℤ) := by exact_mod_cast hdig2
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      omega
  -- Now |ξ - ξ'| ≤ (1/q) * (q/p)^n for all n, so ξ = ξ'
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have hppos : (0 : ℝ) < (p : ℝ) := cast_p_pos hq hqp
  have hbound : ∀ n : ℕ, |ξ - ξ'| ≤ (1 / (q : ℝ)) * ((q : ℝ) / (p : ℝ)) ^ n := by
    intro n
    have h1 := zFloor_add_zFract (p := p) (q := q) hξ.1 n
    have h2 := zFloor_add_zFract (p := p) (q := q) hξ'.1 n
    have heq : (ξ - ξ') * ((p : ℝ) / (q : ℝ)) ^ n = zFract p q ξ n - zFract p q ξ' n := by
      rw [sub_mul, ← h1, ← h2, hfloors n]
      ring
    have habs_fract : |zFract p q ξ n - zFract p q ξ' n| ≤ 1 / (q : ℝ) := by
      unfold zFract
      have ha1 := Int.fract_nonneg (ξ * ((p : ℝ) / (q : ℝ)) ^ n)
      have ha2 := hξ.2 n
      have hb1 := Int.fract_nonneg (ξ' * ((p : ℝ) / (q : ℝ)) ^ n)
      have hb2 := hξ'.2 n
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hpow_pos : (0 : ℝ) < ((p : ℝ) / (q : ℝ)) ^ n := by positivity
    have hmul : |ξ - ξ'| * ((p : ℝ) / (q : ℝ)) ^ n ≤ 1 / (q : ℝ) := by
      rw [← abs_of_pos hpow_pos, ← abs_mul, heq]
      exact habs_fract
    have hinv : (((p : ℝ) / (q : ℝ)) ^ n)⁻¹ = ((q : ℝ) / (p : ℝ)) ^ n := by
      rw [← inv_pow, inv_div]
    calc |ξ - ξ'| = (|ξ - ξ'| * ((p : ℝ) / (q : ℝ)) ^ n) * (((p : ℝ) / (q : ℝ)) ^ n)⁻¹ := by
            field_simp [ne_of_gt hpow_pos]
      _ ≤ (1 / (q : ℝ)) * ((q : ℝ) / (p : ℝ)) ^ n := by
            rw [hinv]
            exact mul_le_mul_of_nonneg_right hmul (by positivity)
  by_contra hne
  have hpos : 0 < |ξ - ξ'| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hlt1 : (q : ℝ) / (p : ℝ) < 1 := by
    rw [div_lt_one hppos]
    exact_mod_cast hqp
  have hnn : 0 ≤ (q : ℝ) / (p : ℝ) := by positivity
  have htend : Filter.Tendsto (fun n : ℕ => (1 / (q : ℝ)) * ((q : ℝ) / (p : ℝ)) ^ n)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt1).const_mul (1 / (q : ℝ))
  have hev := (tendsto_order.mp htend).2 |ξ - ξ'| hpos
  obtain ⟨n, hn⟩ := hev.exists
  linarith [hbound n]

/-- Exact right-endpoint branch count `m(b) = ⌈p b⌉ - 1`. -/
noncomputable def mOf (p : ℕ) (b : ℝ) : ℕ :=
  Int.toNat (Int.ceil ((p : ℝ) * b) - 1)

lemma mOf_spec {p : ℕ} (hp : 1 ≤ p) {b : ℝ} (hb : 0 < b) :
    (mOf p b : ℝ) < (p : ℝ) * b ∧ (p : ℝ) * b ≤ (mOf p b : ℝ) + 1 := by
  have hpb_pos : (0 : ℝ) < (p : ℝ) * b := by positivity
  have hceil_pos : (1 : ℤ) ≤ Int.ceil ((p : ℝ) * b) := by
    have : (0 : ℤ) < Int.ceil ((p : ℝ) * b) := Int.ceil_pos.mpr hpb_pos
    omega
  have hcast : (mOf p b : ℝ) = (Int.ceil ((p : ℝ) * b) : ℝ) - 1 := by
    unfold mOf
    have hnn : 0 ≤ Int.ceil ((p : ℝ) * b) - 1 := by omega
    have h1 : ((Int.toNat (Int.ceil ((p : ℝ) * b) - 1) : ℤ) : ℝ) =
        ((Int.ceil ((p : ℝ) * b) - 1 : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg hnn]
    simpa [Int.cast_sub, Int.cast_one] using h1
  rw [hcast]
  constructor
  · have := Int.ceil_lt_add_one ((p : ℝ) * b)
    linarith
  · have := Int.le_ceil ((p : ℝ) * b)
    linarith

lemma mOf_le_D {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2) (hcop : Nat.Coprime p q)
    {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1 / (q : ℝ)) :
    mOf p b ≤ D_pq p q := by
  have hspec := mOf_spec (by omega : 1 ≤ p) hb0
  have hDb := (D_pq_bounds hq hqp hpq2 hcop).2.2.2
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have hpble : (p : ℝ) * b ≤ (p : ℝ) / (q : ℝ) := by
    calc (p : ℝ) * b ≤ (p : ℝ) * (1 / (q : ℝ)) := mul_le_mul_of_nonneg_left hb1 (by positivity)
      _ = (p : ℝ) / (q : ℝ) := by ring
  have hlt : (p : ℝ) / (q : ℝ) < ((D_pq p q + 1 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hqpos]
    have : (p : ℝ) < (q : ℝ) * ((D_pq p q + 1 : ℕ) : ℝ) := by exact_mod_cast hDb
    linarith
  have hm_lt : (mOf p b : ℝ) < ((D_pq p q + 1 : ℕ) : ℝ) := lt_trans hspec.1 (lt_of_le_of_lt hpble hlt)
  have hnat : mOf p b < D_pq p q + 1 := by exact_mod_cast hm_lt
  omega

lemma mOf_one_div_q {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2) (hcop : Nat.Coprime p q) :
    mOf p (1 / (q : ℝ)) = D_pq p q := by
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have hspec := mOf_spec (by omega : 1 ≤ p) (by positivity : (0 : ℝ) < 1 / (q : ℝ))
  have hDb := D_pq_bounds hq hqp hpq2 hcop
  have hD_lt : ((D_pq p q : ℕ) : ℝ) < (p : ℝ) * (1 / (q : ℝ)) := by
    rw [mul_one_div, lt_div_iff₀ hqpos]
    have : (q : ℝ) * (D_pq p q : ℝ) < (p : ℝ) := by exact_mod_cast hDb.2.2.1
    linarith
  have hlt_D1 : (p : ℝ) * (1 / (q : ℝ)) < ((D_pq p q + 1 : ℕ) : ℝ) := by
    rw [mul_one_div, div_lt_iff₀ hqpos]
    have : (p : ℝ) < (q : ℝ) * ((D_pq p q + 1 : ℕ) : ℝ) := by exact_mod_cast hDb.2.2.2
    linarith
  have h1 : (D_pq p q : ℝ) < (mOf p (1 / (q : ℝ)) : ℝ) + 1 := lt_of_lt_of_le hD_lt hspec.2
  have h2 : (mOf p (1 / (q : ℝ)) : ℝ) < (D_pq p q : ℝ) + 1 := by
    have := lt_trans hspec.1 hlt_D1
    push_cast at this; linarith
  have h1' : D_pq p q < mOf p (1 / (q : ℝ)) + 1 := by exact_mod_cast h1
  have h2' : mOf p (1 / (q : ℝ)) < D_pq p q + 1 := by exact_mod_cast h2
  omega

lemma mOf_eq_zero_iff {p : ℕ} (hp : 1 ≤ p) {b : ℝ} (hb : 0 < b) :
    mOf p b = 0 ↔ (p : ℝ) * b ≤ 1 := by
  have hspec := mOf_spec hp hb
  constructor
  · intro h0
    rw [h0] at hspec
    simpa using hspec.2
  · intro hle
    by_contra hne
    have hge1 : (1 : ℝ) ≤ (mOf p b : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hne)
    linarith [hspec.1]

/-- Right-endpoint transition `stepB p q b d` along digit `d ∈ {0, ..., m(b)}`. -/
noncomputable def stepB (p q : ℕ) (b : ℝ) (d : ℕ) : ℝ :=
  if d < mOf p b then 1 / (q : ℝ) else ((p : ℝ) * b - (mOf p b : ℝ)) / (q : ℝ)

lemma stepB_mem_Ioc {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) {b : ℝ} (hb : 0 < b) (d : ℕ) :
    stepB p q b d ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have hspec := mOf_spec (by omega : 1 ≤ p) hb
  unfold stepB
  split_ifs
  · exact ⟨by positivity, le_rfl⟩
  · constructor
    · exact div_pos (by linarith [hspec.1]) hqpos
    · rw [div_le_div_iff_of_pos_right hqpos]
      linarith [hspec.2]

/-- Exact finite tree of valid `k`-letter words starting from right endpoint `b ∈ (0, 1/q]`. -/
noncomputable def SigmaFrom (p q : ℕ) : ℕ → ℝ → Finset (List ℕ)
  | 0, _ => {[]}
  | k + 1, b =>
    (Finset.range (mOf p b + 1)).biUnion fun d =>
      (SigmaFrom p q k (stepB p q b d)).image (fun w => d :: w)

/-- Exact cylinder validity language `Σ_{p/q}^{(k)}` of length `k` words starting from `b = 1/q`. -/
noncomputable def SigmaZ (p q k : ℕ) : Finset (List ℕ) :=
  SigmaFrom p q k (1 / (q : ℝ))

lemma mem_SigmaFrom_length {p q : ℕ} :
    ∀ {k : ℕ} {b : ℝ} {w : List ℕ}, w ∈ SigmaFrom p q k b → w.length = k
  | 0, _, w, hw => by
    simp only [SigmaFrom, Finset.mem_singleton] at hw
    simp [hw]
  | k + 1, b, w, hw => by
    simp only [SigmaFrom, Finset.mem_biUnion, Finset.mem_image] at hw
    rcases hw with ⟨d, _, w', hw', rfl⟩
    simp [mem_SigmaFrom_length hw']

lemma mem_SigmaFrom_digits_le {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2)
    (hcop : Nat.Coprime p q) :
    ∀ {k : ℕ} {b : ℝ}, b ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)) →
      ∀ {w : List ℕ}, w ∈ SigmaFrom p q k b → ∀ d ∈ w, d ≤ D_pq p q
  | 0, _, _, w, hw, d, hd => by
    simp only [SigmaFrom, Finset.mem_singleton] at hw
    subst hw; simp at hd
  | k + 1, b, hb, w, hw, d, hd => by
    simp only [SigmaFrom, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hw
    rcases hw with ⟨d0, hd0, w', hw', rfl⟩
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hd'
    · have hm := mOf_le_D hq hqp hpq2 hcop hb.1 hb.2
      omega
    · exact mem_SigmaFrom_digits_le hq hqp hpq2 hcop (stepB_mem_Ioc hq hqp hb.1 d0) hw' d hd'

/-- First `k` digits extracted from a `Z_{p/q}`-number `ξ`. -/
noncomputable def zWord (p q k : ℕ) (ξ : ℝ) : List ℕ :=
  List.ofFn (fun j : Fin k => zDigit p q ξ j)

lemma zOrbit_mem_SigmaFrom {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2)
    (hcop : Nat.Coprime p q) {ξ : ℝ} (hξ : IsZNumber p q ξ) :
    ∀ (k start : ℕ) (b : ℝ), b ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)) →
      zFract p q ξ start < b →
      List.ofFn (fun j : Fin k => zDigit p q ξ (start + j)) ∈ SigmaFrom p q k b := by
  intro k
  induction k with
  | zero =>
    intro start b _ _
    simp [SigmaFrom]
  | succ k ih =>
    intro start b hb hlt
    have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
    have hppos : (0 : ℝ) < (p : ℝ) := cast_p_pos hq hqp
    have hspec := zDigit_spec hq hqp hpq2 hcop hξ start
    have hm_spec := mOf_spec (by omega : 1 ≤ p) hb.1
    have hd_le_m : zDigit p q ξ start ≤ mOf p b := by
      have h1 : (zDigit p q ξ start : ℝ) ≤ (p : ℝ) * zFract p q ξ start :=
        Nat.floor_le (mul_nonneg hppos.le (Int.fract_nonneg _))
      have h2 : (p : ℝ) * zFract p q ξ start < (p : ℝ) * b :=
        mul_lt_mul_of_pos_left hlt hppos
      have h3 : (zDigit p q ξ start : ℝ) < (mOf p b : ℝ) + 1 :=
        lt_of_lt_of_le (lt_of_le_of_lt h1 h2) hm_spec.2
      have h4 : zDigit p q ξ start < mOf p b + 1 := by exact_mod_cast h3
      omega
    have hnext_lt : zFract p q ξ (start + 1) < stepB p q b (zDigit p q ξ start) := by
      unfold stepB
      split_ifs with hltm
      · exact hξ.2 (start + 1)
      · have heqm : zDigit p q ξ start = mOf p b := by omega
        rw [hspec.2.2, heqm]
        exact div_lt_div_of_pos_right (by nlinarith) hqpos
    have htail : List.ofFn (fun j : Fin k => zDigit p q ξ ((start + 1) + j)) ∈
        SigmaFrom p q k (stepB p q b (zDigit p q ξ start)) :=
      ih (start + 1) (stepB p q b (zDigit p q ξ start)) (stepB_mem_Ioc hq hqp hb.1 _) hnext_lt
    simp only [SigmaFrom, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    refine ⟨zDigit p q ξ start, by omega,
            List.ofFn (fun j : Fin k => zDigit p q ξ ((start + 1) + j)), htail, ?_⟩
    rw [List.ofFn_succ]
    congr 1
    refine List.ofFn_inj.mpr ?_
    ext j
    simp [Nat.add_comm, Nat.add_left_comm]

lemma zWord_mem_SigmaZ {p q k : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2)
    (hcop : Nat.Coprime p q) {ξ : ℝ} (hξ : IsZNumber p q ξ) :
    zWord p q k ξ ∈ SigmaZ p q k := by
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have h := zOrbit_mem_SigmaFrom hq hqp hpq2 hcop hξ k 0 (1 / (q : ℝ))
    ⟨by positivity, le_rfl⟩ (hξ.2 0)
  simpa [zWord, SigmaZ] using h

/-- Exact `q`-adic encoding `Ψ_k^{(p,q)}(w) = - ∑_{j=0}^{k-1} w_j q^j p^{-(j+1)} ∈ ZMod (q^k)`. -/
def psiZMod (p q k : ℕ) (w : List ℕ) : ZMod (q ^ k) :=
  - ∑ j : Fin k, ((w.getD j 0 : ℕ) : ZMod (q ^ k)) *
      ((q : ZMod (q ^ k)) ^ (j : ℕ)) *
      (((p : ZMod (q ^ k))⁻¹) ^ ((j : ℕ) + 1))

lemma p_isUnit_zmod {p q k : ℕ} (hcop : Nat.Coprime p q) :
    IsUnit (p : ZMod (q ^ k)) := by
  have hcopk : Nat.Coprime p (q ^ k) := hcop.pow_right k
  rw [← ZMod.coe_unitOfCoprime p hcopk]
  exact Units.isUnit _

lemma p_mul_inv_zmod {p q k : ℕ} (hcop : Nat.Coprime p q) :
    (p : ZMod (q ^ k)) * (p : ZMod (q ^ k))⁻¹ = 1 :=
  ZMod.mul_inv_of_unit _ (p_isUnit_zmod hcop)

/-- Every `Z_{p/q}`-number `ξ` encodes modulo `q^k` to `psiZMod p q k (zWord p q k ξ)`. -/
theorem zNumber_psiZMod_eq {p q k : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2)
    (hcop : Nat.Coprime p q) {ξ : ℝ} (hξ : IsZNumber p q ξ) :
    ((Int.floor ξ).toNat : ZMod (q ^ k)) = psiZMod p q k (zWord p q k ξ) := by
  have hpinv : (p : ZMod (q ^ k)) * (p : ZMod (q ^ k))⁻¹ = 1 := p_mul_inv_zmod hcop
  let x : ℕ → ZMod (q ^ k) := fun j => (zFloor p q ξ j : ZMod (q ^ k))
  let F : ℕ → ZMod (q ^ k) := fun j =>
    ((q : ZMod (q ^ k)) ^ j) * (((p : ZMod (q ^ k))⁻¹) ^ j) * x j
  have hstep : ∀ j : ℕ,
      F (j + 1) - F j =
        ((zDigit p q ξ j : ℕ) : ZMod (q ^ k)) *
          ((q : ZMod (q ^ k)) ^ j) * (((p : ZMod (q ^ k))⁻¹) ^ (j + 1)) := by
    intro j
    have hd := (zDigit_spec hq hqp hpq2 hcop hξ j).1
    have hdz : (q : ZMod (q ^ k)) * x (j + 1) - (p : ZMod (q ^ k)) * x j =
        ((zDigit p q ξ j : ℕ) : ZMod (q ^ k)) := by
      have hcast := congrArg (Int.cast (R := ZMod (q ^ k))) hd
      simpa [x] using hcast
    calc F (j + 1) - F j
        = (q : ZMod (q ^ k)) ^ j * ((p : ZMod (q ^ k))⁻¹) ^ (j + 1) *
            ((q : ZMod (q ^ k)) * x (j + 1) - (p : ZMod (q ^ k)) * x j) := by
          simp only [F, pow_succ]
          have hcancel : (p : ZMod (q ^ k))⁻¹ * (p : ZMod (q ^ k)) = 1 := by
            rw [mul_comm, hpinv]
          linear_combination ((q : ZMod (q ^ k)) ^ j * ((p : ZMod (q ^ k))⁻¹) ^ j * x j) * hcancel
      _ = ((zDigit p q ξ j : ℕ) : ZMod (q ^ k)) *
            ((q : ZMod (q ^ k)) ^ j) * (((p : ZMod (q ^ k))⁻¹) ^ (j + 1)) := by
          rw [hdz]; ring
  have htel : ∑ j ∈ Finset.range k, (F (j + 1) - F j) = F k - F 0 :=
    Finset.sum_range_sub F k
  have hFk : F k = 0 := by
    simp only [F]
    have hqk : (q : ZMod (q ^ k)) ^ k = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [hqk, zero_mul, zero_mul]
  have hF0 : F 0 = ((Int.floor ξ).toNat : ZMod (q ^ k)) := by
    simp only [F, pow_zero, one_mul, x, zFloor, pow_zero, mul_one]
    have hfloor_nn : 0 ≤ Int.floor ξ := Int.floor_nonneg.mpr hξ.1.le
    have hnat : Nat.floor ξ = (Int.floor ξ).toNat := by
      have h1 : (Nat.floor ξ : ℤ) = Int.floor ξ := Int.natCast_floor_eq_floor hξ.1.le
      omega
    rw [hnat]
  have hsum_eq : ∑ j : Fin k, (((zWord p q k ξ).getD j 0 : ℕ) : ZMod (q ^ k)) *
        ((q : ZMod (q ^ k)) ^ (j : ℕ)) * (((p : ZMod (q ^ k))⁻¹) ^ ((j : ℕ) + 1)) =
      ∑ j ∈ Finset.range k, (F (j + 1) - F j) := by
    rw [Fin.sum_univ_eq_sum_range (fun j =>
      (((zWord p q k ξ).getD j 0 : ℕ) : ZMod (q ^ k)) *
        ((q : ZMod (q ^ k)) ^ j) * (((p : ZMod (q ^ k))⁻¹) ^ (j + 1)))]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < k := Finset.mem_range.mp hj
    have hget : (zWord p q k ξ).getD j 0 = zDigit p q ξ j := by
      simp [zWord, List.getD_eq_getElem?_getD, hjlt]
    rw [hget, ← hstep j]
  unfold psiZMod
  rw [hsum_eq, htel, hFk, hF0, zero_sub, neg_neg]

theorem zSet_exists_psiZMod {p q k : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2)
    (hcop : Nat.Coprime p q) (X : ℝ) :
    ∀ ξ ∈ ZSet p q X, ∃ w ∈ SigmaZ p q k, ((Int.floor ξ).toNat : ZMod (q ^ k)) = psiZMod p q k w := by
  intro ξ hξ
  exact ⟨zWord p q k ξ, zWord_mem_SigmaZ hq hqp hpq2 hcop hξ.2,
         zNumber_psiZMod_eq hq hqp hpq2 hcop hξ.2⟩

lemma zmod_inv_pow_mul_pow {p q k : ℕ} (hcop : Nat.Coprime p q) (a b : ℕ) :
    ((p : ZMod (q ^ k))⁻¹) ^ a * (p : ZMod (q ^ k)) ^ (a + b) = (p : ZMod (q ^ k)) ^ b := by
  have hpinv : (p : ZMod (q ^ k))⁻¹ * (p : ZMod (q ^ k)) = 1 := by
    rw [mul_comm]; exact p_mul_inv_zmod hcop
  rw [pow_add, ← mul_assoc, ← mul_pow, hpinv, one_pow, one_mul]

lemma zmod_inv_pow_add_mul_pow {p q k : ℕ} (hcop : Nat.Coprime p q) (a b : ℕ) :
    ((p : ZMod (q ^ k))⁻¹) ^ (a + b) * (p : ZMod (q ^ k)) ^ b = ((p : ZMod (q ^ k))⁻¹) ^ a := by
  have hpinv : (p : ZMod (q ^ k))⁻¹ * (p : ZMod (q ^ k)) = 1 := by
    rw [mul_comm]; exact p_mul_inv_zmod hcop
  rw [pow_add, mul_assoc, ← mul_pow, hpinv, one_pow, mul_one]

/-- Injectivity of `psiZMod p q k` on all length-`k` words with digits in `{0, ..., q - 1}`. -/
lemma psiZMod_injective_of_digits_lt {p q k : ℕ} (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    {w₁ w₂ : List ℕ} (hlen₁ : w₁.length = k) (hlen₂ : w₂.length = k)
    (hlt₁ : ∀ d ∈ w₁, d < q) (hlt₂ : ∀ d ∈ w₂, d < q)
    (heq : psiZMod p q k w₁ = psiZMod p q k w₂) : w₁ = w₂ := by
  have hsum_eq :
      ∑ j : Fin k, ((w₁.getD j 0 : ℕ) : ZMod (q ^ k)) *
          ((q : ZMod (q ^ k)) ^ (j : ℕ)) * ((p : ZMod (q ^ k)) ^ (k - 1 - (j : ℕ))) =
      ∑ j : Fin k, ((w₂.getD j 0 : ℕ) : ZMod (q ^ k)) *
          ((q : ZMod (q ^ k)) ^ (j : ℕ)) * ((p : ZMod (q ^ k)) ^ (k - 1 - (j : ℕ))) := by
    have hneg : -psiZMod p q k w₁ = -psiZMod p q k w₂ := congrArg Neg.neg heq
    have hmul := congrArg (fun z : ZMod (q ^ k) => z * (p : ZMod (q ^ k)) ^ k) hneg
    simp only [psiZMod, neg_neg, Finset.sum_mul] at hmul
    refine (Eq.trans ?_ (hmul.trans ?_))
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hsplit : k = ((j : ℕ) + 1) + (k - 1 - (j : ℕ)) := by omega
      have hkp : (p : ZMod (q ^ k)) ^ k =
          (p : ZMod (q ^ k)) ^ (((j : ℕ) + 1) + (k - 1 - (j : ℕ))) := congrArg _ hsplit
      rw [mul_assoc _ (((p : ZMod (q ^ k))⁻¹) ^ ((j : ℕ) + 1)), hkp, zmod_inv_pow_mul_pow hcop]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hsplit : k = ((j : ℕ) + 1) + (k - 1 - (j : ℕ)) := by omega
      have hkp : (p : ZMod (q ^ k)) ^ k =
          (p : ZMod (q ^ k)) ^ (((j : ℕ) + 1) + (k - 1 - (j : ℕ))) := congrArg _ hsplit
      rw [mul_assoc _ (((p : ZMod (q ^ k))⁻¹) ^ ((j : ℕ) + 1)), hkp, zmod_inv_pow_mul_pow hcop]
  -- Convert ZMod equality to exact Nat divisibility
  let S : List ℕ → ℕ := fun w =>
    ∑ j : Fin k, w.getD j 0 * q ^ (j : ℕ) * p ^ (k - 1 - (j : ℕ))
  have hcastS : ((S w₁ : ℕ) : ZMod (q ^ k)) = ((S w₂ : ℕ) : ZMod (q ^ k)) := by
    simpa [S] using hsum_eq
  have hmodk : S w₁ ≡ S w₂ [MOD q ^ k] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcastS
  have hget_eq : ∀ j : ℕ, j < k → w₁.getD j 0 = w₂.getD j 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hjk
      have hdvd_j1 : q ^ (j + 1) ∣ q ^ k := Nat.pow_dvd_pow q (by omega)
      have hmodj1 : S w₁ ≡ S w₂ [MOD q ^ (j + 1)] := hmodk.of_dvd hdvd_j1
      -- Split each sum into i < j (equal by IH), i = j, and i > j (divisible by q^(j+1))
      have hsplitS : ∀ w : List ℕ,
          S w ≡ (∑ i ∈ Finset.range j, w.getD i 0 * q ^ i * p ^ (k - 1 - i)) +
                w.getD j 0 * q ^ j * p ^ (k - 1 - j) [MOD q ^ (j + 1)] := by
        intro w
        unfold S
        rw [Fin.sum_univ_eq_sum_range (fun i => w.getD i 0 * q ^ i * p ^ (k - 1 - i))]
        have hdecomp : ∑ i ∈ Finset.range k, w.getD i 0 * q ^ i * p ^ (k - 1 - i) =
            (∑ i ∈ Finset.range (j + 1), w.getD i 0 * q ^ i * p ^ (k - 1 - i)) +
            (∑ i ∈ Finset.Ico (j + 1) k, w.getD i 0 * q ^ i * p ^ (k - 1 - i)) := by
          rw [← Finset.sum_union]
          · congr 1
            ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          · exact Finset.disjoint_left.mpr fun i hi1 hi2 => by
              simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2; omega
        rw [hdecomp, Finset.sum_range_succ]
        have htail_dvd : q ^ (j + 1) ∣
            ∑ i ∈ Finset.Ico (j + 1) k, w.getD i 0 * q ^ i * p ^ (k - 1 - i) := by
          refine Finset.dvd_sum fun i hi => ?_
          have hge : j + 1 ≤ i := (Finset.mem_Ico.mp hi).1
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.pow_dvd_pow q hge) _) _
        have htail_mod : ∑ i ∈ Finset.Ico (j + 1) k, w.getD i 0 * q ^ i * p ^ (k - 1 - i) ≡ 0 [MOD q ^ (j + 1)] :=
          Nat.modEq_zero_iff_dvd.mpr htail_dvd
        have hadd := (Nat.ModEq.refl
          ((∑ i ∈ Finset.range j, w.getD i 0 * q ^ i * p ^ (k - 1 - i)) +
            w.getD j 0 * q ^ j * p ^ (k - 1 - j))).add htail_mod
        simpa [Nat.add_zero] using hadd
      have hpre_eq :
          ∑ i ∈ Finset.range j, w₁.getD i 0 * q ^ i * p ^ (k - 1 - i) =
          ∑ i ∈ Finset.range j, w₂.getD i 0 * q ^ i * p ^ (k - 1 - i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hij : i < j := Finset.mem_range.mp hi
        rw [ih i hij (by omega)]
      have hterm_mod :
          w₁.getD j 0 * q ^ j * p ^ (k - 1 - j) ≡
          w₂.getD j 0 * q ^ j * p ^ (k - 1 - j) [MOD q ^ (j + 1)] := by
        have h1 := (hsplitS w₁).symm.trans (hmodj1.trans (hsplitS w₂))
        rw [hpre_eq] at h1
        exact Nat.ModEq.add_left_cancel' _ h1
      have hterm_mod' :
          q ^ j * (w₁.getD j 0 * p ^ (k - 1 - j)) ≡
          q ^ j * (w₂.getD j 0 * p ^ (k - 1 - j)) [MOD q ^ j * q] := by
        have hpow : q ^ (j + 1) = q ^ j * q := Nat.pow_succ q j
        rw [← hpow]
        have h1 : q ^ j * (w₁.getD j 0 * p ^ (k - 1 - j)) = w₁.getD j 0 * q ^ j * p ^ (k - 1 - j) := by ring
        have h2 : q ^ j * (w₂.getD j 0 * p ^ (k - 1 - j)) = w₂.getD j 0 * q ^ j * p ^ (k - 1 - j) := by ring
        rw [h1, h2]
        exact hterm_mod
      have hmodq : w₁.getD j 0 * p ^ (k - 1 - j) ≡ w₂.getD j 0 * p ^ (k - 1 - j) [MOD q] :=
        Nat.ModEq.mul_left_cancel' (ne_of_gt (Nat.pow_pos (by omega : 0 < q))) hterm_mod'
      have hcop_pow : Nat.Coprime (p ^ (k - 1 - j)) q := hcop.pow_left _
      have hmodq_w : w₁.getD j 0 ≡ w₂.getD j 0 [MOD q] :=
        Nat.ModEq.cancel_right_of_coprime hcop_pow.symm hmodq
      have hlt1 : w₁.getD j 0 < q := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact hlt₁ _ (List.getElem_mem _)
      have hlt2 : w₂.getD j 0 < q := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact hlt₂ _ (List.getElem_mem _)
      unfold Nat.ModEq at hmodq_w
      rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmodq_w
  refine List.ext_getElem (hlen₁.trans hlen₂.symm) fun j hj1 hj2 => ?_
  have h := hget_eq j (by omega)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1,
             List.getElem?_eq_getElem hj2, Option.getD_some] at h
  exact h

/-- **Injectivity of `psiZMod p q k` on `SigmaZ p q k`**. -/
theorem psiZMod_injective {p q k : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2)
    (hcop : Nat.Coprime p q) :
    Set.InjOn (psiZMod p q k) (SigmaZ p q k : Set (List ℕ)) := by
  intro w₁ hw₁ w₂ hw₂ heq
  have hDlt : D_pq p q < q := (D_pq_bounds hq hqp hpq2 hcop).2.1
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have hb : (1 / (q : ℝ)) ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)) := ⟨by positivity, le_rfl⟩
  exact psiZMod_injective_of_digits_lt hq hcop
    (mem_SigmaFrom_length hw₁) (mem_SigmaFrom_length hw₂)
    (fun d hd => lt_of_le_of_lt (mem_SigmaFrom_digits_le hq hqp hpq2 hcop hb hw₁ d hd) hDlt)
    (fun d hd => lt_of_le_of_lt (mem_SigmaFrom_digits_le hq hqp hpq2 hcop hb hw₂ d hd) hDlt)
    heq

/-! ## Section 2: Exact Twisted Transfer Operator `M_op`, Perron Operator `P_op`, and Fourier Identity -/

/-- Unique residue `M_k ∈ {0, ..., q^k - 1}` with `p^k * M_k ≡ -1 (mod q^k)`. -/
def Mk (p q k : ℕ) : ℕ :=
  ((-(((p : ZMod (q ^ k))⁻¹) ^ k)) : ZMod (q ^ k)).val

lemma Mk_cast_zmod {p q k : ℕ} (hq : 1 ≤ q) :
    ((Mk p q k : ℕ) : ZMod (q ^ k)) = -(((p : ZMod (q ^ k))⁻¹) ^ k) := by
  have : NeZero (q ^ k) := ⟨ne_of_gt (Nat.pow_pos (by omega))⟩
  exact ZMod.natCast_zmod_val _

lemma Mk_coprime_q {p q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hcop : Nat.Coprime p q) :
    Nat.Coprime (Mk p q k) q := by
  have hMpos : 0 < q ^ k := Nat.pow_pos (by omega)
  have : NeZero (q ^ k) := ⟨ne_of_gt hMpos⟩
  have hpinv : (p : ZMod (q ^ k)) * (p : ZMod (q ^ k))⁻¹ = 1 := p_mul_inv_zmod hcop
  have hprod : ((p ^ k * Mk p q k : ℕ) : ZMod (q ^ k)) = -1 := by
    rw [Nat.cast_mul, Nat.cast_pow, Mk_cast_zmod (by omega)]
    rw [mul_neg, ← mul_pow, hpinv, one_pow]
  have hprod_add : ((p ^ k * Mk p q k + 1 : ℕ) : ZMod (q ^ k)) = 0 := by
    rw [Nat.cast_add, Nat.cast_one, hprod, neg_add_cancel]
  have hdvd : q ^ k ∣ p ^ k * Mk p q k + 1 := (ZMod.natCast_eq_zero_iff _ _).mp hprod_add
  have hqdvd : q ∣ p ^ k * Mk p q k + 1 := dvd_trans (dvd_pow_self q (by omega)) hdvd
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set g := Nat.gcd (Mk p q k) q
  have hg1 : g ∣ Mk p q k := Nat.gcd_dvd_left _ _
  have hg2 : g ∣ q := Nat.gcd_dvd_right _ _
  have hg_sum : g ∣ p ^ k * Mk p q k + 1 := dvd_trans hg2 hqdvd
  have hg_one : g ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hg1 _)).mp hg_sum
  have := Nat.eq_one_of_dvd_one hg_one
  exact hne this

/-- Exact twisted angle sequence `θ_j(r) = (r.val * M_k / q) * (p/q)^(k - 1 - j)`. -/
noncomputable def thetaSeq (p q k : ℕ) (r : ZMod (q ^ k)) (j : ℕ) : ℝ :=
  ((r.val : ℝ) * (Mk p q k : ℝ) / (q : ℝ)) * (((p : ℝ) / (q : ℝ)) ^ (k - 1 - j))

/-- List of twisted angles `[θ_0(r), ..., θ_{k-1}(r)]`. -/
noncomputable def thetaList (p q k : ℕ) (r : ZMod (q ^ k)) : List ℝ :=
  List.ofFn (fun j : Fin k => thetaSeq p q k r j)

/-- Unnormalized twisted transfer operator `(M_θ g)(b)`. -/
noncomputable def M_op (p q : ℕ) (θ : ℝ) (g : ℝ → ℂ) (b : ℝ) : ℂ :=
  (∑ d ∈ Finset.range (mOf p b), eC ((d : ℝ) * θ) * g (1 / (q : ℝ))) +
  eC ((mOf p b : ℝ) * θ) * g (((p : ℝ) * b - (mOf p b : ℝ)) / (q : ℝ))

lemma M_op_eq_sum_stepB (p q : ℕ) (θ : ℝ) (g : ℝ → ℂ) (b : ℝ) :
    M_op p q θ g b = ∑ d ∈ Finset.range (mOf p b + 1), eC ((d : ℝ) * θ) * g (stepB p q b d) := by
  rw [Finset.sum_range_succ]
  unfold M_op
  congr 1
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hlt : d < mOf p b := Finset.mem_range.mp hd
    simp [stepB, hlt]
  · simp [stepB]

/-- Iterated composition of `M_op` along a list of angles `[θ_0, ..., θ_{k-1}]`. -/
noncomputable def applyMChain (p q : ℕ) : List ℝ → (ℝ → ℂ) → (ℝ → ℂ)
  | [], g => g
  | θ :: θs, g => M_op p q θ (applyMChain p q θs g)

/-- Exact Perron-normalized twisted Markov operator `(P_θ f)(b)`. -/
noncomputable def P_op (p q : ℕ) (θ : ℝ) (f : ℝ → ℂ) (b : ℝ) : ℂ :=
  (∑ d ∈ Finset.range (mOf p b),
    ((1 : ℂ) / ((p : ℂ) * (b : ℂ))) * eC ((d : ℝ) * θ) * f (1 / (q : ℝ))) +
  ((((p : ℝ) * b - (mOf p b : ℝ)) / ((p : ℝ) * b) : ℝ) : ℂ) *
    eC ((mOf p b : ℝ) * θ) * f (((p : ℝ) * b - (mOf p b : ℝ)) / (q : ℝ))

/-- Iterated composition of `P_op` along a list of angles `[θ_0, ..., θ_{k-1}]`. -/
noncomputable def applyPChain (p q : ℕ) : List ℝ → (ℝ → ℂ) → (ℝ → ℂ)
  | [], f => f
  | θ :: θs, f => P_op p q θ (applyPChain p q θs f)

lemma applyPChain_append (p q : ℕ) (l₁ l₂ : List ℝ) (f : ℝ → ℂ) :
    applyPChain p q (l₁ ++ l₂) f = applyPChain p q l₁ (applyPChain p q l₂ f) := by
  induction l₁ with
  | nil => rfl
  | cons θ l₁ ih =>
    simp [applyPChain, ih]

/-- Real nonnegative Perron-normalized Markov operator `(P_0 f)(b)`. -/
noncomputable def P0_real (p q : ℕ) (f : ℝ → ℝ) (b : ℝ) : ℝ :=
  ((mOf p b : ℝ) / ((p : ℝ) * b)) * f (1 / (q : ℝ)) +
  (((p : ℝ) * b - (mOf p b : ℝ)) / ((p : ℝ) * b)) * f (((p : ℝ) * b - (mOf p b : ℝ)) / (q : ℝ))

lemma P_op_apply (p q : ℕ) (θ : ℝ) (f : ℝ → ℂ) (b : ℝ) :
    P_op p q θ f b =
      (∑ d ∈ Finset.range (mOf p b),
        ((1 : ℂ) / ((p : ℂ) * (b : ℂ))) * eC ((d : ℝ) * θ) * f (1 / (q : ℝ))) +
      ((((p : ℝ) * b - (mOf p b : ℝ)) / ((p : ℝ) * b) : ℝ) : ℂ) *
        eC ((mOf p b : ℝ) * θ) * f (((p : ℝ) * b - (mOf p b : ℝ)) / (q : ℝ)) := rfl

lemma P0_real_apply (p q : ℕ) (f : ℝ → ℝ) (b : ℝ) :
    P0_real p q f b =
      ((mOf p b : ℝ) / ((p : ℝ) * b)) * f (1 / (q : ℝ)) +
      (((p : ℝ) * b - (mOf p b : ℝ)) / ((p : ℝ) * b)) * f (((p : ℝ) * b - (mOf p b : ℝ)) / (q : ℝ)) := rfl

/-- Reciprocal function `φ(b) = 1/b` (complex and real versions). -/
noncomputable def phiC (b : ℝ) : ℂ := (1 : ℂ) / (b : ℂ)
noncomputable def phiR (b : ℝ) : ℝ := 1 / b

/-- Exact Perron eigenfunction identity: `(M_0 h)(b) = (p / q) h(b)` for `h(b) = b`. -/
theorem M_op_perron_eigen {p q : ℕ} (hq : 1 ≤ q) (b : ℝ) :
    M_op p q 0 (fun x => (x : ℂ)) b = ((p : ℂ) / (q : ℂ)) * (b : ℂ) := by
  have hqne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold M_op
  simp only [mul_zero, eC_zero, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp [hqne]
  ring

/-- Exact conjugation identity: `M_θ(h · f)(b) = (p/q) · b · (P_θ f)(b)`. -/
lemma M_op_conj_P_op {p q : ℕ} (hq : 1 ≤ q) (hp : 1 ≤ p) (θ : ℝ) (f : ℝ → ℂ)
    {b : ℝ} (hb : 0 < b) :
    M_op p q θ (fun x => (x : ℂ) * f x) b = ((p : ℂ) / (q : ℂ)) * (b : ℂ) * P_op p q θ f b := by
  have hqne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hb)
  unfold M_op P_op
  rw [mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun d _ => ?_
    push_cast
    field_simp [hqne, hpne, hbne]
  · push_cast
    field_simp [hqne, hpne, hbne]

lemma applyMChain_conj_PChain {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) :
    ∀ (θs : List ℝ) (f : ℝ → ℂ) {b : ℝ}, 0 < b →
      applyMChain p q θs (fun x => (x : ℂ) * f x) b =
        ((p : ℂ) / (q : ℂ)) ^ θs.length * (b : ℂ) * applyPChain p q θs f b
  | [], f, b, _ => by simp [applyMChain, applyPChain]
  | θ :: θs, f, b, hb => by
    simp only [applyMChain, applyPChain, List.length_cons]
    have hstep_eq : M_op p q θ (applyMChain p q θs (fun x => (x : ℂ) * f x)) b =
        M_op p q θ (fun x => ((p : ℂ) / (q : ℂ)) ^ θs.length * ((x : ℂ) * applyPChain p q θs f x)) b := by
      have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
      have h1 : 0 < 1 / (q : ℝ) := by positivity
      have h2 : 0 < ((p : ℝ) * b - (mOf p b : ℝ)) / (q : ℝ) :=
        div_pos (by linarith [(mOf_spec (by omega : 1 ≤ p) hb).1]) hqpos
      unfold M_op
      rw [applyMChain_conj_PChain hq hqp θs f h1, applyMChain_conj_PChain hq hqp θs f h2]
      simp [mul_assoc]
    rw [hstep_eq]
    have hpull : ∀ (c : ℂ) (g : ℝ → ℂ),
        M_op p q θ (fun x => c * g x) b = c * M_op p q θ g b := by
      intro c g; unfold M_op; rw [mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun d _ => by ring
      · ring
    rw [hpull, M_op_conj_P_op (by omega) (by omega) θ _ hb, pow_succ]
    ring

lemma applyMChain_one_eq_sum {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) :
    ∀ (θs : List ℝ) (b : ℝ), 0 < b →
      applyMChain p q θs (fun _ => 1) b =
        ∑ w ∈ SigmaFrom p q θs.length b,
          eC (∑ j : Fin θs.length, (w.getD j 0 : ℝ) * θs.getD j 0)
  | [], b, _ => by
    simp [applyMChain, SigmaFrom, eC_zero]
  | θ :: θs, b, hb => by
    simp only [applyMChain, List.length_cons, SigmaFrom]
    rw [M_op_eq_sum_stepB]
    have hdisj : Set.PairwiseDisjoint (Finset.range (mOf p b + 1) : Set ℕ)
        (fun d => (SigmaFrom p q θs.length (stepB p q b d)).image (fun w => d :: w)) := by
      intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [Finset.mem_image] at hw₁ hw₂
      rcases hw₁ with ⟨w₁, _, rfl⟩
      rcases hw₂ with ⟨w₂, _, hcons⟩
      exact hne (List.cons.inj hcons).1.symm
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hinj : Set.InjOn (fun w : List ℕ => d :: w)
        (SigmaFrom p q θs.length (stepB p q b d) : Set (List ℕ)) :=
      fun _ _ _ _ h => (List.cons.inj h).2
    rw [Finset.sum_image hinj]
    have hstep_pos : 0 < stepB p q b d := (stepB_mem_Ioc hq hqp hb d).1
    rw [applyMChain_one_eq_sum hq hqp θs (stepB p q b d) hstep_pos, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← eC_add, Fin.sum_univ_succ]
    congr 1

lemma eC_thetaSeq_eq_charZMod {p q k : ℕ} (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (r : ZMod (q ^ k)) (j : Fin k) (d : ℕ) :
    eC ((d : ℝ) * thetaSeq p q k r j) =
      charZMod q k r (- ((d : ZMod (q ^ k)) * ((q : ZMod (q ^ k)) ^ (j : ℕ)) *
        (((p : ZMod (q ^ k))⁻¹) ^ ((j : ℕ) + 1)))) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
  have harg : (d : ℝ) * thetaSeq p q k r j =
      ((r.val : ℝ) * ((d * Mk p q k * p ^ (k - 1 - (j : ℕ)) * q ^ (j : ℕ) : ℕ) : ℝ)) /
        ((q ^ k : ℕ) : ℝ) := by
    unfold thetaSeq
    rw [div_pow]
    push_cast
    have hqpow : (q : ℝ) ^ k = (q : ℝ) * (q : ℝ) ^ (k - 1 - (j : ℕ)) * (q : ℝ) ^ (j : ℕ) := by
      rw [← pow_succ', ← pow_add]
      congr 1; omega
    rw [hqpow]
    field_simp [hqne]
  rw [harg, ← charZMod_natCast (by omega : 1 ≤ q)]
  congr 1
  push_cast
  rw [Mk_cast_zmod (by omega : 1 ≤ q)]
  have hpow : (((p : ZMod (q ^ k))⁻¹) ^ k) * (p : ZMod (q ^ k)) ^ (k - 1 - (j : ℕ)) =
      ((p : ZMod (q ^ k))⁻¹) ^ ((j : ℕ) + 1) := by
    have hk_eq : k = ((j : ℕ) + 1) + (k - 1 - (j : ℕ)) := by omega
    have hkp : ((p : ZMod (q ^ k))⁻¹) ^ k =
        ((p : ZMod (q ^ k))⁻¹) ^ (((j : ℕ) + 1) + (k - 1 - (j : ℕ))) := congrArg _ hk_eq
    rw [hkp, zmod_inv_pow_add_mul_pow hcop]
  calc (d : ZMod (q ^ k)) * -((p : ZMod (q ^ k))⁻¹ ^ k) *
        (p : ZMod (q ^ k)) ^ (k - 1 - (j : ℕ)) * (q : ZMod (q ^ k)) ^ (j : ℕ)
      = -((d : ZMod (q ^ k)) * (q : ZMod (q ^ k)) ^ (j : ℕ) *
          (((p : ZMod (q ^ k))⁻¹) ^ k * (p : ZMod (q ^ k)) ^ (k - 1 - (j : ℕ)))) := by ring
    _ = -((d : ZMod (q ^ k)) * (q : ZMod (q ^ k)) ^ (j : ℕ) *
          ((p : ZMod (q ^ k))⁻¹) ^ ((j : ℕ) + 1)) := by rw [hpow]

/-- **Exact Fourier Identity (Step 2)**:
`∑_{w ∈ Σ_{p/q}^{(k)}} e(r · Ψ_k(w) / q^k) = (1/q) (p/q)^k (P_{θ_0} ⋯ P_{θ_{k-1}} φ)(1/q)`. -/
theorem exact_fourier_identity {p q k : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hcop : Nat.Coprime p q)
    (r : ZMod (q ^ k)) :
    ∑ w ∈ SigmaZ p q k, charZMod q k r (psiZMod p q k w) =
      (1 / (q : ℂ)) * ((p : ℂ) / (q : ℂ)) ^ k *
        applyPChain p q (thetaList p q k r) phiC (1 / (q : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have h1q_pos : (0 : ℝ) < 1 / (q : ℝ) := by positivity
  have hlen : (thetaList p q k r).length = k := List.length_ofFn
  have hconj := applyMChain_conj_PChain hq hqp (thetaList p q k r) phiC h1q_pos
  have hphi_eq : applyMChain p q (thetaList p q k r) (fun x => (x : ℂ) * phiC x) (1 / (q : ℝ)) =
      applyMChain p q (thetaList p q k r) (fun _ => 1) (1 / (q : ℝ)) := by
    have haux : ∀ (θs : List ℝ) (b : ℝ), 0 < b →
        applyMChain p q θs (fun x => (x : ℂ) * phiC x) b =
        applyMChain p q θs (fun _ => 1) b := by
      intro θs
      induction θs with
      | nil =>
        intro b hb
        simp [applyMChain, phiC, Complex.ofReal_ne_zero.mpr (ne_of_gt hb)]
      | cons θ θs ih =>
        intro b hb
        simp only [applyMChain]
        unfold M_op
        have h1 : 0 < 1 / (q : ℝ) := by positivity
        have h2 : 0 < ((p : ℝ) * b - (mOf p b : ℝ)) / (q : ℝ) :=
          div_pos (by linarith [(mOf_spec (by omega : 1 ≤ p) hb).1]) hqpos
        rw [ih _ h1, ih _ h2]
    exact haux _ _ h1q_pos
  rw [hphi_eq, applyMChain_one_eq_sum hq hqp (thetaList p q k r) (1 / (q : ℝ)) h1q_pos, hlen] at hconj
  have hlhs : ∑ w ∈ SigmaZ p q k, charZMod q k r (psiZMod p q k w) =
      ∑ w ∈ SigmaFrom p q k (1 / (q : ℝ)),
        eC (∑ j : Fin k, (w.getD j 0 : ℝ) * (thetaList p q k r).getD j 0) := by
    unfold SigmaZ
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold psiZMod
    rw [← Finset.sum_neg_distrib, charZMod_sum (by omega : 1 ≤ q)]
    have heC_sum : ∀ (s : Finset (Fin k)) (f : Fin k → ℝ),
        eC (∑ j ∈ s, f j) = ∏ j ∈ s, eC (f j) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [eC_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, eC_add, ih]
    rw [heC_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hget : (thetaList p q k r).getD j 0 = thetaSeq p q k r j := by
      simp [thetaList, List.getD_eq_getElem?_getD, j.isLt]
    rw [hget, eC_thetaSeq_eq_charZMod hq hcop r j (w.getD j 0)]
  rw [hlhs, hconj]
  push_cast
  ring

/-- Normalized Fourier coefficient `μ̂_{p/q, k}(r)`. -/
noncomputable def muHat (p q k : ℕ) (r : ZMod (q ^ k)) : ℂ :=
  (∑ w ∈ SigmaZ p q k, charZMod q k r (psiZMod p q k w)) / ((SigmaZ p q k).card : ℂ)

lemma norm_muHat_le_one {p q k : ℕ} (hcard : 0 < (SigmaZ p q k).card) (r : ZMod (q ^ k)) :
    ‖muHat p q k r‖ ≤ 1 := by
  unfold muHat
  rw [norm_div, Complex.norm_natCast]
  have hpos : (0 : ℝ) < ((SigmaZ p q k).card : ℝ) := Nat.cast_pos.mpr hcard
  rw [div_le_one hpos]
  calc ‖∑ w ∈ SigmaZ p q k, charZMod q k r (psiZMod p q k w)‖
      ≤ ∑ w ∈ SigmaZ p q k, ‖charZMod q k r (psiZMod p q k w)‖ := norm_sum_le _ _
    _ = ∑ _w ∈ SigmaZ p q k, (1 : ℝ) := Finset.sum_congr rfl fun w _ => charZMod_norm q k r _
    _ = ((SigmaZ p q k).card : ℝ) := by simp

/-! ## Section 3: Universal Foster–Lyapunov Drift, Cardinality Bounds, and Neutral Block Bound -/

/-- Foster–Lyapunov drift constant `K_{p,q} = p q / (p - q)`. -/
noncomputable def K_pq (p q : ℕ) : ℝ :=
  ((p : ℝ) * (q : ℝ)) / ((p : ℝ) - (q : ℝ))

lemma K_pq_pos {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) : 0 < K_pq p q := by
  unfold K_pq
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have hppos : (0 : ℝ) < (p : ℝ) := cast_p_pos hq hqp
  have h1 : (0 : ℝ) < (p : ℝ) - (q : ℝ) := by
    have : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
    linarith
  positivity

lemma q_le_K_pq {p q : ℕ} (_hq : 2 ≤ q) (hqp : q < p) : (q : ℝ) ≤ K_pq p q := by
  unfold K_pq
  have hpmq : (0 : ℝ) < (p : ℝ) - (q : ℝ) := by
    have : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
    linarith
  rw [le_div_iff₀ hpmq]
  nlinarith

lemma P0_real_const {p q : ℕ} (hp : 1 ≤ p) (c : ℝ) {b : ℝ} (hb : 0 < b) :
    P0_real p q (fun _ => c) b = c := by
  unfold P0_real
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hpb : (p : ℝ) * b ≠ 0 := ne_of_gt (mul_pos hppos hb)
  field_simp [hpb]
  ring

lemma P0_real_add (p q : ℕ) (f g : ℝ → ℝ) (b : ℝ) :
    P0_real p q (fun x => f x + g x) b = P0_real p q f b + P0_real p q g b := by
  unfold P0_real; ring

lemma P0_real_sub (p q : ℕ) (f g : ℝ → ℝ) (b : ℝ) :
    P0_real p q (fun x => f x - g x) b = P0_real p q f b - P0_real p q g b := by
  unfold P0_real; ring

lemma P0_real_const_mul (p q : ℕ) (c : ℝ) (f : ℝ → ℝ) (b : ℝ) :
    P0_real p q (fun x => c * f x) b = c * P0_real p q f b := by
  unfold P0_real; ring

lemma P0_real_mono {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) {f g : ℝ → ℝ}
    (hfg : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)), f x ≤ g x)
    {b : ℝ} (hb : 0 < b) :
    P0_real p q f b ≤ P0_real p q g b := by
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have hppos : (0 : ℝ) < (p : ℝ) := cast_p_pos hq hqp
  have hspec := mOf_spec (by omega : 1 ≤ p) hb
  have hpb : 0 < (p : ℝ) * b := mul_pos hppos hb
  have hw1 : 0 ≤ (mOf p b : ℝ) / ((p : ℝ) * b) := div_nonneg (Nat.cast_nonneg _) hpb.le
  have hw2 : 0 ≤ ((p : ℝ) * b - (mOf p b : ℝ)) / ((p : ℝ) * b) :=
    div_nonneg (by linarith [hspec.1]) hpb.le
  have h1q : (1 / (q : ℝ)) ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)) := ⟨by positivity, le_rfl⟩
  have h2b : (((p : ℝ) * b - (mOf p b : ℝ)) / (q : ℝ)) ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)) := by
    exact ⟨div_pos (by linarith [hspec.1]) hqpos,
           (div_le_div_iff_of_pos_right hqpos).mpr (by linarith [hspec.2])⟩
  unfold P0_real
  exact add_le_add (mul_le_mul_of_nonneg_left (hfg _ h1q) hw1)
    (mul_le_mul_of_nonneg_left (hfg _ h2b) hw2)

lemma P0_real_iter_mono {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) :
    ∀ (n : ℕ) {f g : ℝ → ℝ},
      (∀ x ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)), f x ≤ g x) →
      ∀ b ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)),
        (P0_real p q)^[n] f b ≤ (P0_real p q)^[n] g b
  | 0, _, _, hfg, b, hb => hfg b hb
  | n + 1, f, g, hfg, b, hb => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact P0_real_mono hq hqp (fun x hx => P0_real_iter_mono hq hqp n hfg x hx) hb.1

lemma P0_real_iter_const {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) (c : ℝ) :
    ∀ (n : ℕ) {b : ℝ}, b ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)) →
      (P0_real p q)^[n] (fun _ => c) b = c
  | 0, _, _ => rfl
  | n + 1, b, hb => by
    rw [Function.iterate_succ_apply']
    have hstep : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)),
        (P0_real p q)^[n] (fun _ => c) x = c := fun x hx => P0_real_iter_const hq hqp c n hx
    have h1 := P0_real_mono hq hqp (fun x hx => le_of_eq (hstep x hx)) hb.1
    have h2 := P0_real_mono hq hqp (fun x hx => le_of_eq (hstep x hx).symm) hb.1
    rw [P0_real_const (by omega) c hb.1] at h1 h2
    exact le_antisymm h1 h2

lemma P0_real_iter_add (p q : ℕ) :
    ∀ (n : ℕ) (f g : ℝ → ℝ) (b : ℝ),
      (P0_real p q)^[n] (fun x => f x + g x) b =
        (P0_real p q)^[n] f b + (P0_real p q)^[n] g b
  | 0, _, _, _ => rfl
  | n + 1, f, g, b => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    have heq : (P0_real p q)^[n] (fun x => f x + g x) =
        fun x => (P0_real p q)^[n] f x + (P0_real p q)^[n] g x :=
      funext (P0_real_iter_add p q n f g)
    rw [heq, P0_real_add]

lemma P0_real_iter_sub (p q : ℕ) :
    ∀ (n : ℕ) (f g : ℝ → ℝ) (b : ℝ),
      (P0_real p q)^[n] (fun x => f x - g x) b =
        (P0_real p q)^[n] f b - (P0_real p q)^[n] g b
  | 0, _, _, _ => rfl
  | n + 1, f, g, b => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    have heq : (P0_real p q)^[n] (fun x => f x - g x) =
        fun x => (P0_real p q)^[n] f x - (P0_real p q)^[n] g x :=
      funext (P0_real_iter_sub p q n f g)
    rw [heq, P0_real_sub]

lemma P0_real_iter_const_mul (p q : ℕ) (c : ℝ) :
    ∀ (n : ℕ) (f : ℝ → ℝ) (b : ℝ),
      (P0_real p q)^[n] (fun x => c * f x) b = c * (P0_real p q)^[n] f b
  | 0, _, _ => rfl
  | n + 1, f, b => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have heq : (P0_real p q)^[n] (fun x => c * f x) = fun x => c * (P0_real p q)^[n] f x :=
      funext (P0_real_iter_const_mul p q c n f)
    rw [heq, P0_real_const_mul]

lemma norm_P_op_le {p q : ℕ} (hp : 1 ≤ p) (θ : ℝ) (f : ℝ → ℂ) {b : ℝ} (hb : 0 < b) :
    ‖P_op p q θ f b‖ ≤ P0_real p q (fun x => ‖f x‖) b := by
  have hspec := mOf_spec hp hb
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hpb : 0 < (p : ℝ) * b := mul_pos hppos hb
  unfold P_op P0_real
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
  · calc ‖∑ d ∈ Finset.range (mOf p b),
            ((1 : ℂ) / ((p : ℂ) * (b : ℂ))) * eC ((d : ℝ) * θ) * f (1 / (q : ℝ))‖
        ≤ ∑ d ∈ Finset.range (mOf p b),
            ‖((1 : ℂ) / ((p : ℂ) * (b : ℂ))) * eC ((d : ℝ) * θ) * f (1 / (q : ℝ))‖ :=
          norm_sum_le _ _
      _ = ∑ _d ∈ Finset.range (mOf p b), (1 / ((p : ℝ) * b)) * ‖f (1 / (q : ℝ))‖ := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [norm_mul, norm_mul, eC_norm, mul_one, norm_div, norm_one, norm_mul,
              Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hb.le]
      _ = ((mOf p b : ℝ) / ((p : ℝ) * b)) * ‖f (1 / (q : ℝ))‖ := by
          simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]; ring
  · rw [norm_mul, norm_mul, eC_norm, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (by linarith [hspec.1]) hpb.le)]

lemma norm_applyPChain_le {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) :
    ∀ (θs : List ℝ) (f : ℝ → ℂ) {b : ℝ}, b ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)) →
      ‖applyPChain p q θs f b‖ ≤ (P0_real p q)^[θs.length] (fun x => ‖f x‖) b
  | [], _, _, _ => le_rfl
  | θ :: θs, f, b, hb => by
    simp only [applyPChain, List.length_cons, Function.iterate_succ_apply']
    refine le_trans (norm_P_op_le (by omega) θ _ hb.1) ?_
    exact P0_real_mono hq hqp (fun x hx => norm_applyPChain_le hq hqp θs f hx) hb.1

lemma applyPChain_zero_ofReal {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) :
    ∀ (k : ℕ) (f : ℝ → ℝ) {b : ℝ}, b ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)) →
      applyPChain p q (List.replicate k 0) (fun x => (f x : ℂ)) b =
        (((P0_real p q)^[k] f b : ℝ) : ℂ)
  | 0, _, _, _ => rfl
  | k + 1, f, b, hb => by
    simp only [List.replicate_succ, applyPChain, Function.iterate_succ_apply']
    have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
    have h1q : (1 / (q : ℝ)) ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)) := ⟨by positivity, le_rfl⟩
    have hspec := mOf_spec (by omega : 1 ≤ p) hb.1
    have h2b : (((p : ℝ) * b - (mOf p b : ℝ)) / (q : ℝ)) ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)) :=
      ⟨div_pos (by linarith [hspec.1]) hqpos,
       (div_le_div_iff_of_pos_right hqpos).mpr (by linarith [hspec.2])⟩
    rw [P_op_apply, P0_real_apply]
    rw [applyPChain_zero_ofReal hq hqp k f h1q, applyPChain_zero_ofReal hq hqp k f h2b]
    simp only [mul_zero, eC_zero, mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

/-- **Universal Foster–Lyapunov Drift (Step 3)**: `(P_0 φ)(b) ≤ (q / p) φ(b) + q`. -/
theorem foster_lyapunov_drift_real {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p)
    {b : ℝ} (hb : 0 < b) :
    P0_real p q phiR b ≤ ((q : ℝ) / (p : ℝ)) * phiR b + (q : ℝ) := by
  have hspec := mOf_spec (by omega : 1 ≤ p) hb
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have hppos : (0 : ℝ) < (p : ℝ) := cast_p_pos hq hqp
  have hpb : 0 < (p : ℝ) * b := mul_pos hppos hb
  have hrem : 0 < (p : ℝ) * b - (mOf p b : ℝ) := by linarith [hspec.1]
  unfold P0_real phiR
  have hterm2 :
      (((p : ℝ) * b - (mOf p b : ℝ)) / ((p : ℝ) * b)) *
        (1 / (((p : ℝ) * b - (mOf p b : ℝ)) / (q : ℝ))) =
      ((q : ℝ) / (p : ℝ)) * (1 / b) := by
    field_simp [ne_of_gt hqpos, ne_of_gt hppos, ne_of_gt hb, ne_of_gt hrem]
  have hterm1 : ((mOf p b : ℝ) / ((p : ℝ) * b)) * (1 / (1 / (q : ℝ))) ≤ (q : ℝ) := by
    rw [one_div_one_div]
    have hfrac : (mOf p b : ℝ) / ((p : ℝ) * b) ≤ 1 := (div_le_one hpb).mpr hspec.1.le
    nlinarith
  linarith

/-- **Iterated Foster–Lyapunov Drift**: `(P_0^n φ)(b) ≤ (q/p)^n φ(b) + K (1 - (q/p)^n)`. -/
theorem iterated_foster_lyapunov_real {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) :
    ∀ (n : ℕ) {b : ℝ}, b ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)) →
      (P0_real p q)^[n] phiR b ≤
        ((q : ℝ) / (p : ℝ)) ^ n * phiR b + K_pq p q * (1 - ((q : ℝ) / (p : ℝ)) ^ n)
  | 0, b, _ => by simp
  | n + 1, b, hb => by
    rw [Function.iterate_succ_apply']
    have hstep := P0_real_mono hq hqp (fun x hx => iterated_foster_lyapunov_real hq hqp n hx) hb.1
    rw [P0_real_add, P0_real_const_mul, P0_real_const (by omega) _ hb.1] at hstep
    have hfl := foster_lyapunov_drift_real hq hqp hb.1
    have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
    have hppos : (0 : ℝ) < (p : ℝ) := cast_p_pos hq hqp
    have hpmq : (0 : ℝ) < (p : ℝ) - (q : ℝ) := by
      have : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
      linarith
    have hK_id : ((q : ℝ) / (p : ℝ)) ^ n * (q : ℝ) + K_pq p q * (1 - ((q : ℝ) / (p : ℝ)) ^ n) =
        K_pq p q * (1 - ((q : ℝ) / (p : ℝ)) ^ (n + 1)) := by
      unfold K_pq
      rw [pow_succ]
      field_simp [ne_of_gt hppos, ne_of_gt hpmq]
      ring
    have h1 := mul_le_mul_of_nonneg_left hfl (by positivity : (0 : ℝ) ≤ ((q : ℝ) / (p : ℝ)) ^ n)
    calc P0_real p q ((P0_real p q)^[n] phiR) b
        ≤ ((q : ℝ) / (p : ℝ)) ^ n * P0_real p q phiR b +
            K_pq p q * (1 - ((q : ℝ) / (p : ℝ)) ^ n) := hstep
      _ ≤ ((q : ℝ) / (p : ℝ)) ^ n * (((q : ℝ) / (p : ℝ)) * phiR b + (q : ℝ)) +
            K_pq p q * (1 - ((q : ℝ) / (p : ℝ)) ^ n) := by linarith
      _ = ((q : ℝ) / (p : ℝ)) ^ (n + 1) * phiR b +
            K_pq p q * (1 - ((q : ℝ) / (p : ℝ)) ^ (n + 1)) := by
          rw [mul_add, ← mul_assoc, ← pow_succ, add_assoc, hK_id]

/-- Exact cardinality formula for `SigmaZ p q k` in terms of `P_0^k φ (1/q)`. -/
lemma SigmaZ_card_eq_P0_iter {p q k : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hcop : Nat.Coprime p q) :
    ((SigmaZ p q k).card : ℝ) =
      (1 / (q : ℝ)) * ((p : ℝ) / (q : ℝ)) ^ k * (P0_real p q)^[k] phiR (1 / (q : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have hfour := exact_fourier_identity hq hqp hcop (k := k) (0 : ZMod (q ^ k))
  have hlhs : ∑ w ∈ SigmaZ p q k, charZMod q k 0 (psiZMod p q k w) = ((SigmaZ p q k).card : ℂ) := by
    simp [charZMod_zero_left]
  have htheta0 : thetaList p q k (0 : ZMod (q ^ k)) = List.replicate k 0 := by
    unfold thetaList thetaSeq
    refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
    simp [ZMod.val_zero]
  have hphi_eq : phiC = fun x => (phiR x : ℂ) := by
    ext x; simp [phiC, phiR]
  rw [hlhs, htheta0, hphi_eq, applyPChain_zero_ofReal hq hqp k phiR ⟨by positivity, le_rfl⟩] at hfour
  apply Complex.ofReal_injective
  push_cast
  exact hfour

/-- **Cardinality Bounds on `Σ_{p/q}^{(k)}` (Step 3)**:
`(p / q)^k ≤ |Σ_{p/q}^{(k)}| ≤ ((2p - q) / (p - q)) (p / q)^k`. -/
theorem SigmaZ_card_bounds {p q k : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hcop : Nat.Coprime p q) :
    ((p : ℝ) / (q : ℝ)) ^ k ≤ ((SigmaZ p q k).card : ℝ) ∧
    ((SigmaZ p q k).card : ℝ) ≤
      ((2 * (p : ℝ) - (q : ℝ)) / ((p : ℝ) - (q : ℝ))) * ((p : ℝ) / (q : ℝ)) ^ k := by
  rw [SigmaZ_card_eq_P0_iter hq hqp hcop]
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have hppos : (0 : ℝ) < (p : ℝ) := cast_p_pos hq hqp
  have hpmq : (0 : ℝ) < (p : ℝ) - (q : ℝ) := by
    have : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
    linarith
  have h1q : (1 / (q : ℝ)) ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)) := ⟨by positivity, le_rfl⟩
  constructor
  · have hphi_ge : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)), (q : ℝ) ≤ phiR x := by
      intro x hx
      unfold phiR
      rw [le_div_iff₀ hx.1]
      have h1 := mul_le_mul_of_nonneg_left hx.2 hqpos.le
      rwa [mul_one_div_cancel (ne_of_gt hqpos)] at h1
    have hge := P0_real_iter_mono hq hqp k hphi_ge (1 / (q : ℝ)) h1q
    rw [P0_real_iter_const hq hqp (q : ℝ) k h1q] at hge
    calc ((p : ℝ) / (q : ℝ)) ^ k
        = (1 / (q : ℝ)) * ((p : ℝ) / (q : ℝ)) ^ k * (q : ℝ) := by
            field_simp [ne_of_gt hqpos]
      _ ≤ (1 / (q : ℝ)) * ((p : ℝ) / (q : ℝ)) ^ k * (P0_real p q)^[k] phiR (1 / (q : ℝ)) := by
            exact mul_le_mul_of_nonneg_left hge (by positivity)
  · have hfl := iterated_foster_lyapunov_real hq hqp k h1q
    have hphi1q : phiR (1 / (q : ℝ)) = (q : ℝ) := by simp [phiR]
    rw [hphi1q] at hfl
    have hqK := q_le_K_pq hq hqp
    have hrpow_nn : 0 ≤ ((q : ℝ) / (p : ℝ)) ^ k := by positivity
    have hupper_phi : (P0_real p q)^[k] phiR (1 / (q : ℝ)) ≤ K_pq p q := by
      calc (P0_real p q)^[k] phiR (1 / (q : ℝ))
          ≤ ((q : ℝ) / (p : ℝ)) ^ k * (q : ℝ) + K_pq p q * (1 - ((q : ℝ) / (p : ℝ)) ^ k) := hfl
        _ ≤ ((q : ℝ) / (p : ℝ)) ^ k * K_pq p q + K_pq p q * (1 - ((q : ℝ) / (p : ℝ)) ^ k) := by
            nlinarith
        _ = K_pq p q := by ring
    have hK_le : (1 / (q : ℝ)) * K_pq p q ≤ (2 * (p : ℝ) - (q : ℝ)) / ((p : ℝ) - (q : ℝ)) := by
      unfold K_pq
      rw [one_div_mul_eq_div, div_div, mul_div_mul_right (p : ℝ) ((p : ℝ) - (q : ℝ)) (ne_of_gt hqpos)]
      exact div_le_div_of_nonneg_right (by linarith) hpmq.le
    calc (1 / (q : ℝ)) * ((p : ℝ) / (q : ℝ)) ^ k * (P0_real p q)^[k] phiR (1 / (q : ℝ))
        ≤ (1 / (q : ℝ)) * ((p : ℝ) / (q : ℝ)) ^ k * K_pq p q :=
          mul_le_mul_of_nonneg_left hupper_phi (by positivity)
      _ = ((1 / (q : ℝ)) * K_pq p q) * ((p : ℝ) / (q : ℝ)) ^ k := by ring
      _ ≤ ((2 * (p : ℝ) - (q : ℝ)) / ((p : ℝ) - (q : ℝ))) * ((p : ℝ) / (q : ℝ)) ^ k :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)

/-- Weighted Lyapunov function `W(b) = 1 + β / b`. -/
noncomputable def W_fn (β b : ℝ) : ℝ := 1 + β * phiR b

lemma W_fn_pos {β b : ℝ} (hβ : 0 < β) (hb : 0 < b) : 0 < W_fn β b := by
  unfold W_fn phiR; positivity

/-- Weighted Banach-space norm `‖f‖_W = sup_{b ∈ (0, 1/q]} |f(b)| / W(b)`. -/
noncomputable def weightedNorm (q : ℕ) (β : ℝ) (f : ℝ → ℂ) : ℝ :=
  sSup ((fun b => ‖f b‖ / W_fn β b) '' Set.Ioc (0 : ℝ) (1 / (q : ℝ)))

/-- Neutral block bound on `P_0^n W`: `(P_0^n W)(b) ≤ (1 + K β) W(b)` for all `n ≥ 0`. -/
lemma P0_real_iter_W_le {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) {β : ℝ} (hβ : 0 < β)
    (n : ℕ) {b : ℝ} (hb : b ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ))) :
    (P0_real p q)^[n] (W_fn β) b ≤ (1 + K_pq p q * β) * W_fn β b := by
  have hppos : (0 : ℝ) < (p : ℝ) := cast_p_pos hq hqp
  unfold W_fn
  rw [P0_real_iter_add, P0_real_iter_const hq hqp 1 n hb, P0_real_iter_const_mul]
  have hfl := iterated_foster_lyapunov_real hq hqp n hb
  have hr_le : ((q : ℝ) / (p : ℝ)) ^ n ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    rw [div_le_one hppos]
    exact_mod_cast le_of_lt hqp
  have hr_nn : 0 ≤ ((q : ℝ) / (p : ℝ)) ^ n := by positivity
  have hK_nn : 0 ≤ K_pq p q := (K_pq_pos hq hqp).le
  have hphi_nn : 0 ≤ phiR b := by unfold phiR; exact div_nonneg zero_le_one hb.1.le
  have h1 := mul_le_mul_of_nonneg_left hfl hβ.le
  have h2 : 0 ≤ β * phiR b * (1 - ((q : ℝ) / (p : ℝ)) ^ n) :=
    mul_nonneg (mul_nonneg hβ.le hphi_nn) (by linarith)
  have h3 : 0 ≤ K_pq p q * β * ((q : ℝ) / (p : ℝ)) ^ n :=
    mul_nonneg (mul_nonneg hK_nn hβ.le) hr_nn
  have h4 : 0 ≤ K_pq p q * β * β * phiR b :=
    mul_nonneg (mul_nonneg (mul_nonneg hK_nn hβ.le) hβ.le) hphi_nn
  linarith

/-- **Neutral Block Pointwise Bound**: any product `M_neut` of arbitrary length multiplies
`W`-bounds by at most `1 + K β`. -/
theorem applyPChain_neutral_pointwise {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p)
    {β M : ℝ} (hβ : 0 < β) (hM : 0 ≤ M) (θs : List ℝ) {f : ℝ → ℂ}
    (hf : ∀ b ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)), ‖f b‖ ≤ M * W_fn β b) :
    ∀ b ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)),
      ‖applyPChain p q θs f b‖ ≤ (1 + K_pq p q * β) * M * W_fn β b := by
  intro b hb
  calc ‖applyPChain p q θs f b‖
      ≤ (P0_real p q)^[θs.length] (fun x => ‖f x‖) b := norm_applyPChain_le hq hqp θs f hb
    _ ≤ (P0_real p q)^[θs.length] (fun x => M * W_fn β x) b :=
        P0_real_iter_mono hq hqp θs.length hf b hb
    _ = M * (P0_real p q)^[θs.length] (W_fn β) b := P0_real_iter_const_mul p q M _ _ _
    _ ≤ M * ((1 + K_pq p q * β) * W_fn β b) :=
        mul_le_mul_of_nonneg_left (P0_real_iter_W_le hq hqp hβ θs.length hb) hM
    _ = (1 + K_pq p q * β) * M * W_fn β b := by ring

/-- **Neutral Block Weighted-Norm Bound**: `‖M_neut f‖_W ≤ (1 + K β) ‖f‖_W`. -/
theorem applyPChain_neutral_weightedNorm {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p)
    {β : ℝ} (hβ : 0 < β) (θs : List ℝ) {f : ℝ → ℂ}
    (hbdd : BddAbove ((fun b => ‖f b‖ / W_fn β b) '' Set.Ioc (0 : ℝ) (1 / (q : ℝ)))) :
    weightedNorm q β (applyPChain p q θs f) ≤ (1 + K_pq p q * β) * weightedNorm q β f := by
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have hM_nn : 0 ≤ weightedNorm q β f := by
    unfold weightedNorm
    exact le_trans (div_nonneg (norm_nonneg _) (W_fn_pos hβ (by positivity)).le)
      (le_csSup hbdd ⟨1 / (q : ℝ), ⟨by positivity, le_rfl⟩, rfl⟩)
  have hf : ∀ b ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)), ‖f b‖ ≤ weightedNorm q β f * W_fn β b := by
    intro b hb
    rw [← div_le_iff₀ (W_fn_pos hβ hb.1)]
    exact le_csSup hbdd ⟨b, hb, rfl⟩
  have hpt := applyPChain_neutral_pointwise hq hqp hβ hM_nn θs hf
  unfold weightedNorm
  apply csSup_le
  · exact ⟨_, 1 / (q : ℝ), ⟨by positivity, le_rfl⟩, rfl⟩
  · rintro y ⟨b, hb, rfl⟩
    rw [div_le_iff₀ (W_fn_pos hβ hb.1)]
    exact hpt b hb

/-! ## Section 4: Core Diamond Cancellation, Universal Contraction, and Mahler `3/2` Specialization -/

/-- Phase threshold `δ_* = 1 / (p + q)`. -/
noncomputable def deltaStar (p q : ℕ) : ℝ := 1 / ((p : ℝ) + (q : ℝ))

lemma deltaStar_pos {p q : ℕ} (hq : 2 ≤ q) : 0 < deltaStar p q := by
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  unfold deltaStar; positivity

lemma deltaStar_le_fifth {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) :
    deltaStar p q ≤ 1 / 5 := by
  unfold deltaStar
  have h5 : (5 : ℝ) ≤ (p : ℝ) + (q : ℝ) := by
    have : 5 ≤ p + q := by omega
    exact_mod_cast this
  exact one_div_le_one_div_of_le (by norm_num) h5

/-- Existence of the minimal deterministic-lift step `s` when `q < p < 2q`. -/
lemma exists_s_pq {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) :
    ∃ s : ℕ, q ^ (s + 2) < p ^ (s + 1) * (p - q) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have hppos : (0 : ℝ) < (p : ℝ) := cast_p_pos hq hqp
  have hgt1 : (1 : ℝ) < (p : ℝ) / (q : ℝ) := by
    rw [one_lt_div hqpos]
    exact_mod_cast hqp
  have htend := tendsto_pow_atTop_atTop_of_one_lt hgt1
  obtain ⟨s, hs⟩ := (Filter.tendsto_atTop.mp htend ((q : ℝ) ^ 2 / ((p : ℝ) * ((p : ℝ) - (q : ℝ))) + 1)).exists
  refine ⟨s, ?_⟩
  have hstrict : (q : ℝ) ^ 2 / ((p : ℝ) * ((p : ℝ) - (q : ℝ))) < ((p : ℝ) / (q : ℝ)) ^ s := by
    linarith
  rw [div_pow] at hstrict
  have hqs_pos : (0 : ℝ) < (q : ℝ) ^ s := by positivity
  have hpmq_pos : (0 : ℝ) < (p : ℝ) - (q : ℝ) := by
    have : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
    linarith
  have hreal : (q : ℝ) ^ (s + 2) < (p : ℝ) ^ (s + 1) * ((p : ℝ) - (q : ℝ)) := by
    rw [div_lt_div_iff₀ (by positivity) hqs_pos] at hstrict
    have hq2 : (q : ℝ) ^ (s + 2) = (q : ℝ) ^ 2 * (q : ℝ) ^ s := by rw [pow_add, mul_comm]
    have hp1 : (p : ℝ) ^ (s + 1) = (p : ℝ) ^ s * (p : ℝ) := pow_succ (p : ℝ) s
    rw [hq2, hp1]; nlinarith
  have hnatR : ((q ^ (s + 2) : ℕ) : ℝ) < ((p ^ (s + 1) * (p - q) : ℕ) : ℝ) := by
    simpa [Nat.cast_sub (le_of_lt hqp)] using hreal
  exact_mod_cast hnatR

/-- Minimal integer `s ≥ 0` with `q^(s+2) < p^(s+1) * (p - q)` (for `q < p < 2q`). -/
noncomputable def s_pq (p q : ℕ) : ℕ :=
  if h : 2 ≤ q ∧ q < p then Nat.find (exists_s_pq h.1 h.2) else 0

lemma s_pq_spec {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) :
    q ^ (s_pq p q + 2) < p ^ (s_pq p q + 1) * (p - q) := by
  unfold s_pq
  simp only [hq, hqp, and_self, ↓reduceDIte]
  exact Nat.find_spec (exists_s_pq hq hqp)

lemma s_pq_min {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) {j : ℕ} (hj : j < s_pq p q) :
    p ^ (j + 1) * (p - q) ≤ q ^ (j + 2) := by
  unfold s_pq at hj
  simp only [hq, hqp, and_self, ↓reduceDIte] at hj
  exact le_of_not_gt (Nat.find_min (exists_s_pq hq hqp) hj)

/-- Core diamond depth `d_core(p, q)`: `s + 2` for `q < p < 2q`, and `1` for `2q ≤ p < q^2`. -/
noncomputable def d_core (p q : ℕ) : ℕ :=
  if p < 2 * q then s_pq p q + 2 else 1

lemma d_core_pos (p q : ℕ) : 1 ≤ d_core p q := by
  unfold d_core; split_ifs <;> omega

/-- Core diamond cancellation constant `κ_{p,q}` (exact Paper I formula for both cases). -/
noncomputable def kappa_pq (p q : ℕ) : ℝ :=
  if p < 2 * q then
    2 * ((q : ℝ) / (p : ℝ)) ^ (d_core p q) * (1 - Real.cos (Real.pi * deltaStar p q))
  else
    ((q : ℝ) / (p : ℝ)) *
      ((D_pq p q : ℝ) -
        Real.sin (Real.pi * (D_pq p q : ℝ) * deltaStar p q) /
        Real.sin (Real.pi * deltaStar p q))

/-- Pre-hitting length `m_pre(p, q) = ⌈log(4q/(p-q)) / log(p/q)⌉₊ + 1`. -/
noncomputable def m_pre (p q : ℕ) : ℕ :=
  Nat.ceil (Real.log (4 * (q : ℝ) / ((p : ℝ) - (q : ℝ))) / Real.log ((p : ℝ) / (q : ℝ))) + 1

lemma m_pre_pos (p q : ℕ) : 1 ≤ m_pre p q := by
  unfold m_pre; omega

/-- Total good block length `m_tot = m_pre + d_core`. -/
noncomputable def m_tot (p q : ℕ) : ℕ := m_pre p q + d_core p q

/-- Pre-hitting probability lower bound `p_hit(p, q) = (q/p) * (D q / p)^(m_pre - 1)`. -/
noncomputable def p_hit (p q : ℕ) : ℝ :=
  ((q : ℝ) / (p : ℝ)) * (((D_pq p q : ℝ) * (q : ℝ)) / (p : ℝ)) ^ (m_pre p q - 1)

/-- Combined good-block cancellation strength `S(p, q) = κ_{p,q} · p_hit(p, q)`. -/
noncomputable def S_pq (p q : ℕ) : ℝ := kappa_pq p q * p_hit p q

/-- Universal contraction factor `r_0(p, q) = 1 - S(p, q) / 16`. -/
noncomputable def r0_pq (p q : ℕ) : ℝ := 1 - S_pq p q / 16

/-! ### Case 1 (`q < p < 2q`): Exact Equal-Weight 2-Path Core Diamond -/

/-- Peeling off the constant `d = 0` path from `1/q` for `m` steps (monotone in upper bound `g`). -/
lemma applyPChain_peel_zero_path {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hp2q : p < 2 * q)
    (hcop : Nat.Coprime p q) :
    ∀ (θs : List ℝ) (f : ℝ → ℂ) (g : ℝ → ℝ),
      (∀ x ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)), ‖f x‖ ≤ g x) →
      ∃ err : ℂ,
        applyPChain p q θs f (1 / (q : ℝ)) =
          (((q : ℝ) / (p : ℝ)) ^ θs.length : ℂ) * f (1 / (q : ℝ)) + err ∧
        ‖err‖ ≤ (P0_real p q)^[θs.length] g (1 / (q : ℝ)) -
          ((q : ℝ) / (p : ℝ)) ^ θs.length * g (1 / (q : ℝ)) := by
  intro θs
  induction θs with
  | nil =>
    intro f g _
    refine ⟨0, by simp [applyPChain], by simp⟩
  | cons θ θs ih =>
    intro f g hfg
    obtain ⟨err', heq', herr'⟩ := ih f g hfg
    have hpq2 : p < q ^ 2 := by rw [sq]; nlinarith
    have hm1 : mOf p (1 / (q : ℝ)) = 1 := by
      rw [mOf_one_div_q hq hqp hpq2 hcop]
      unfold D_pq
      exact Nat.le_antisymm
        (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)))
        (Nat.div_pos (le_of_lt hqp) (by omega))
    have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
    have hppos : (0 : ℝ) < (p : ℝ) := cast_p_pos hq hqp
    have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
    have hpne : (p : ℝ) ≠ 0 := ne_of_gt hppos
    have h1q : (1 / (q : ℝ)) ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)) := ⟨by positivity, le_rfl⟩
    set b1 : ℝ := ((p : ℝ) - (q : ℝ)) / ((q : ℝ) ^ 2)
    have hb1_eq : ((p : ℝ) * (1 / (q : ℝ)) - (1 : ℝ)) / (q : ℝ) = b1 := by
      simp only [b1]; field_simp [hqne]
    have hb1_mem : b1 ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)) := by
      have : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
      have : (p : ℝ) < 2 * (q : ℝ) := by exact_mod_cast hp2q
      constructor
      · exact div_pos (by linarith) (by positivity)
      · rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    have hPop : applyPChain p q (θ :: θs) f (1 / (q : ℝ)) =
        ((q : ℂ) / (p : ℂ)) * applyPChain p q θs f (1 / (q : ℝ)) +
        ((((p : ℝ) - (q : ℝ)) / (p : ℝ) : ℝ) : ℂ) * eC θ * applyPChain p q θs f b1 := by
      simp only [applyPChain]
      unfold P_op
      rw [hm1, Finset.sum_range_one]
      simp only [Nat.cast_zero, zero_mul, eC_zero, mul_one, Nat.cast_one, one_mul, hb1_eq]
      have hw1 : (1 : ℂ) / ((p : ℂ) * ((1 / (q : ℝ) : ℝ) : ℂ)) = (q : ℂ) / (p : ℂ) := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hqne, Complex.ofReal_ne_zero.mpr hpne]
      have hw2 : ((p : ℝ) * (1 / (q : ℝ)) - 1) / ((p : ℝ) * (1 / (q : ℝ))) =
          ((p : ℝ) - (q : ℝ)) / (p : ℝ) := by
        field_simp [hqne, hpne]
      rw [hw1, hw2]
    have hP0 : (P0_real p q)^[θs.length + 1] g (1 / (q : ℝ)) =
        ((q : ℝ) / (p : ℝ)) * (P0_real p q)^[θs.length] g (1 / (q : ℝ)) +
        (((p : ℝ) - (q : ℝ)) / (p : ℝ)) * (P0_real p q)^[θs.length] g b1 := by
      rw [Function.iterate_succ_apply']
      unfold P0_real
      rw [hm1]
      simp only [Nat.cast_one, hb1_eq]
      have hw1 : (1 : ℝ) / ((p : ℝ) * (1 / (q : ℝ))) = (q : ℝ) / (p : ℝ) := by field_simp [hqne, hpne]
      have hw2 : ((p : ℝ) * (1 / (q : ℝ)) - 1) / ((p : ℝ) * (1 / (q : ℝ))) =
          ((p : ℝ) - (q : ℝ)) / (p : ℝ) := by field_simp [hqne, hpne]
      rw [hw1, hw2]
    refine ⟨((q : ℂ) / (p : ℂ)) * err' +
            ((((p : ℝ) - (q : ℝ)) / (p : ℝ) : ℝ) : ℂ) * eC θ * applyPChain p q θs f b1, ?_, ?_⟩
    · rw [hPop, heq', List.length_cons, pow_succ']
      push_cast
      ring
    · rw [List.length_cons, hP0]
      have hterm1 : ‖((q : ℂ) / (p : ℂ)) * err'‖ ≤
          ((q : ℝ) / (p : ℝ)) * ((P0_real p q)^[θs.length] g (1 / (q : ℝ)) -
            ((q : ℝ) / (p : ℝ)) ^ θs.length * g (1 / (q : ℝ))) := by
        rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left herr' (by positivity)
      have hterm2 : ‖((((p : ℝ) - (q : ℝ)) / (p : ℝ) : ℝ) : ℂ) * eC θ * applyPChain p q θs f b1‖ ≤
          (((p : ℝ) - (q : ℝ)) / (p : ℝ)) * (P0_real p q)^[θs.length] g b1 := by
        have hpmq_nn : 0 ≤ ((p : ℝ) - (q : ℝ)) / (p : ℝ) := by
          have : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
          positivity
        rw [norm_mul, norm_mul, eC_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hpmq_nn]
        refine mul_le_mul_of_nonneg_left ?_ hpmq_nn
        exact le_trans (norm_applyPChain_le hq hqp θs f hb1_mem)
          (P0_real_iter_mono hq hqp θs.length hfg b1 hb1_mem)
      calc ‖((q : ℂ) / (p : ℂ)) * err' +
              ((((p : ℝ) - (q : ℝ)) / (p : ℝ) : ℝ) : ℂ) * eC θ * applyPChain p q θs f b1‖
          ≤ ‖((q : ℂ) / (p : ℂ)) * err'‖ +
              ‖((((p : ℝ) - (q : ℝ)) / (p : ℝ) : ℝ) : ℂ) * eC θ * applyPChain p q θs f b1‖ :=
            norm_add_le _ _
        _ ≤ ((q : ℝ) / (p : ℝ)) * ((P0_real p q)^[θs.length] g (1 / (q : ℝ)) -
              ((q : ℝ) / (p : ℝ)) ^ θs.length * g (1 / (q : ℝ))) +
            (((p : ℝ) - (q : ℝ)) / (p : ℝ)) * (P0_real p q)^[θs.length] g b1 :=
            add_le_add hterm1 hterm2
        _ = ((q : ℝ) / (p : ℝ)) * (P0_real p q)^[θs.length] g (1 / (q : ℝ)) +
            (((p : ℝ) - (q : ℝ)) / (p : ℝ)) * (P0_real p q)^[θs.length] g b1 -
            ((q : ℝ) / (p : ℝ)) ^ (θs.length + 1) * g (1 / (q : ℝ)) := by
            rw [pow_succ']; ring

/-- Deterministic steps when `m(b) = 0`: `P_θ f b = f ((p/q) * b)` and `P_0 g b = g ((p/q) * b)`. -/
lemma P_op_of_mOf_zero {p q : ℕ} (hp : 1 ≤ p) (θ : ℝ) (f : ℝ → ℂ) {b : ℝ} (hb : 0 < b)
    (hm : mOf p b = 0) :
    P_op p q θ f b = f (((p : ℝ) / (q : ℝ)) * b) := by
  unfold P_op
  rw [hm]
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, sub_zero, zero_mul,
             eC_zero, mul_one]
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hpb : (p : ℝ) * b ≠ 0 := ne_of_gt (mul_pos hppos hb)
  rw [div_self hpb]
  simp only [Complex.ofReal_one, one_mul]
  congr 1; ring

lemma P0_real_of_mOf_zero {p q : ℕ} (hp : 1 ≤ p) (g : ℝ → ℝ) {b : ℝ} (hb : 0 < b)
    (hm : mOf p b = 0) :
    P0_real p q g b = g (((p : ℝ) / (q : ℝ)) * b) := by
  unfold P0_real
  rw [hm]
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hpb : (p : ℝ) * b ≠ 0 := ne_of_gt (mul_pos hppos hb)
  simp only [Nat.cast_zero, zero_div, zero_mul, zero_add, sub_zero, div_self hpb, one_mul]
  congr 1; ring

/-- **Core Diamond (Case 1: `q < p < 2q`)** at `b = 1/q`. -/
theorem core_diamond_case1 {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hp2q : p < 2 * q)
    (hcop : Nat.Coprime p q) (θ0 : ℝ) (rest : List ℝ)
    (hlen : rest.length = s_pq p q + 1) (hθ0 : deltaStar p q ≤ distInt θ0)
    (f : ℝ → ℂ) (g : ℝ → ℝ)
    (hfg : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)), ‖f x‖ ≤ g x) :
    ‖applyPChain p q (θ0 :: rest) f (1 / (q : ℝ))‖ ≤
      (P0_real p q)^[d_core p q] g (1 / (q : ℝ)) - kappa_pq p q * g (1 / (q : ℝ)) := by
  set s := s_pq p q
  have hd_eq : d_core p q = s + 2 := by unfold d_core; simp [hp2q, s]
  have hκ_eq : kappa_pq p q =
      2 * ((q : ℝ) / (p : ℝ)) ^ (s + 2) * (1 - Real.cos (Real.pi * deltaStar p q)) := by
    unfold kappa_pq; simp [hp2q, hd_eq]
  rw [hd_eq, hκ_eq]
  have hpq2 : p < q ^ 2 := by rw [sq]; nlinarith
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have hppos : (0 : ℝ) < (p : ℝ) := cast_p_pos hq hqp
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
  have hpne : (p : ℝ) ≠ 0 := ne_of_gt hppos
  have hpmq_pos : (0 : ℝ) < (p : ℝ) - (q : ℝ) := by
    have : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
    linarith
  have hm1 : mOf p (1 / (q : ℝ)) = 1 := by
    rw [mOf_one_div_q hq hqp hpq2 hcop]
    unfold D_pq
    exact Nat.le_antisymm
      (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)))
      (Nat.div_pos (le_of_lt hqp) (by omega))
  set b1 : ℝ := ((p : ℝ) - (q : ℝ)) / ((q : ℝ) ^ 2)
  have hb1_eq : ((p : ℝ) * (1 / (q : ℝ)) - 1) / (q : ℝ) = b1 := by simp only [b1]; field_simp [hqne]
  have hb1_pos : 0 < b1 := div_pos hpmq_pos (by positivity)
  -- Split rest into first s steps (deterministic from b1) and final angle θlast
  obtain ⟨pre, θlast, hrest_eq⟩ : ∃ (pre : List ℝ) (θlast : ℝ), rest = pre ++ [θlast] := by
    have hne : rest ≠ [] := by intro h; simp [h] at hlen
    exact ⟨rest.dropLast, rest.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have hpre_len : pre.length = s := by
    have := congrArg List.length hrest_eq
    simp [hlen] at this; omega
  -- Helper: orbit points b_j = (p/q)^j * b1
  let orb : ℕ → ℝ := fun j => ((p : ℝ) / (q : ℝ)) ^ j * b1
  have horb_pos : ∀ j, 0 < orb j := fun j => mul_pos (by positivity) hb1_pos
  have horb_le : ∀ j, j < s → (p : ℝ) * orb j ≤ 1 := by
    intro j hj
    have hmin := s_pq_min hq hqp hj
    have hminR : (p : ℝ) ^ (j + 1) * ((p : ℝ) - (q : ℝ)) ≤ (q : ℝ) ^ (j + 2) := by
      have : ((p ^ (j + 1) * (p - q) : ℕ) : ℝ) ≤ ((q ^ (j + 2) : ℕ) : ℝ) := by exact_mod_cast hmin
      simpa [Nat.cast_sub (le_of_lt hqp)] using this
    simp only [orb, b1, div_pow]
    have hrew : (p : ℝ) * ((p : ℝ) ^ j / (q : ℝ) ^ j * (((p : ℝ) - (q : ℝ)) / (q : ℝ) ^ 2)) =
        ((p : ℝ) ^ (j + 1) * ((p : ℝ) - (q : ℝ))) / (q : ℝ) ^ (j + 2) := by
      rw [pow_succ', pow_add]; ring
    rw [hrew, div_le_one (by positivity)]
    exact hminR
  -- Inductively trace the first s deterministic steps along pre
  have hdet_P : ∀ (k : ℕ) (l : List ℝ), k + l.length = s →
      applyPChain p q l (applyPChain p q [θlast] f) (orb k) =
        applyPChain p q [θlast] f (orb s) := by
    intro k l
    induction l generalizing k with
    | nil =>
      intro hk
      have : k = s := by simpa using hk
      rw [this]; rfl
    | cons θ l ih =>
      intro hk
      simp only [List.length_cons] at hk
      have hks : k < s := by omega
      have hm0 : mOf p (orb k) = 0 := (mOf_eq_zero_iff (by omega) (horb_pos k)).mpr (horb_le k hks)
      simp only [applyPChain]
      rw [P_op_of_mOf_zero (by omega) θ _ (horb_pos k) hm0]
      have hnext : ((p : ℝ) / (q : ℝ)) * orb k = orb (k + 1) := by
        simp only [orb, pow_succ']; ring
      rw [hnext]
      exact ih (k + 1) (by omega)
  have hdet_P0 : ∀ (k m : ℕ), k + m = s →
      (P0_real p q)^[m] (P0_real p q g) (orb k) = P0_real p q g (orb s) := by
    intro k m
    induction m generalizing k with
    | zero =>
      intro hk; have : k = s := by omega
      rw [this]; rfl
    | succ m ih =>
      intro hk
      have hks : k < s := by omega
      have hm0 : mOf p (orb k) = 0 := (mOf_eq_zero_iff (by omega) (horb_pos k)).mpr (horb_le k hks)
      rw [Function.iterate_succ_apply', P0_real_of_mOf_zero (by omega) _ (horb_pos k) hm0]
      have hnext : ((p : ℝ) / (q : ℝ)) * orb k = orb (k + 1) := by
        simp only [orb, pow_succ']; ring
      rw [hnext]
      exact ih (k + 1) (by omega)
  have hpath1_P : applyPChain p q rest f b1 = P_op p q θlast f (orb s) := by
    rw [hrest_eq, applyPChain_append]
    have h0 : orb 0 = b1 := by simp [orb]
    rw [← h0]
    exact hdet_P 0 pre (by omega)
  have hpath1_P0 : (P0_real p q)^[s + 1] g b1 = P0_real p q g (orb s) := by
    have h0 : orb 0 = b1 := by simp [orb]
    rw [← h0, Function.iterate_succ_apply]
    exact hdet_P0 0 s (by omega)
  -- Check mOf p (orb s) = 1
  have hm_orbs : mOf p (orb s) = 1 := by
    have hspec_s := s_pq_spec hq hqp
    have hgt1 : 1 < (p : ℝ) * orb s := by
      have hspecR : (q : ℝ) ^ (s + 2) < (p : ℝ) ^ (s + 1) * ((p : ℝ) - (q : ℝ)) := by
        have : ((q ^ (s + 2) : ℕ) : ℝ) < ((p ^ (s + 1) * (p - q) : ℕ) : ℝ) := by exact_mod_cast hspec_s
        simpa [Nat.cast_sub (le_of_lt hqp)] using this
      simp only [orb, b1, div_pow]
      have hrew : (p : ℝ) * ((p : ℝ) ^ s / (q : ℝ) ^ s * (((p : ℝ) - (q : ℝ)) / (q : ℝ) ^ 2)) =
          ((p : ℝ) ^ (s + 1) * ((p : ℝ) - (q : ℝ))) / (q : ℝ) ^ (s + 2) := by
        rw [pow_succ', pow_add]; ring
      rw [hrew, one_lt_div (by positivity)]
      exact hspecR
    have hle2 : (p : ℝ) * orb s ≤ 2 := by
      rcases Nat.eq_zero_or_pos s with hs0 | hspos
      · simp only [orb, hs0, pow_zero, one_mul, b1]
        have hp2qR : (p : ℝ) < 2 * (q : ℝ) := by exact_mod_cast hp2q
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      · have hprev := horb_le (s - 1) (by omega)
        have hstep : orb s = ((p : ℝ) / (q : ℝ)) * orb (s - 1) := by
          simp only [orb]
          have : s = (s - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
          ring
        rw [hstep]
        have hpq_lt2 : (p : ℝ) / (q : ℝ) < 2 := by
          rw [div_lt_iff₀ hqpos]; exact_mod_cast hp2q
        have : (p : ℝ) * (((p : ℝ) / (q : ℝ)) * orb (s - 1)) =
            ((p : ℝ) / (q : ℝ)) * ((p : ℝ) * orb (s - 1)) := by ring
        rw [this]
        have hpq_pos : 0 < (p : ℝ) / (q : ℝ) := div_pos hppos hqpos
        have hp_orb_pos : 0 < (p : ℝ) * orb (s - 1) := mul_pos hppos (horb_pos (s - 1))
        nlinarith
    have hms := mOf_spec (by omega : 1 ≤ p) (horb_pos s)
    have h1 : (1 : ℝ) < (mOf p (orb s) : ℝ) + 1 := lt_of_lt_of_le hgt1 hms.2
    have h2 : (mOf p (orb s) : ℝ) < 2 := lt_of_lt_of_le hms.1 hle2
    have h1' : 1 < mOf p (orb s) + 1 := by exact_mod_cast h1
    have h2' : mOf p (orb s) < 2 := by exact_mod_cast h2
    omega
  -- Exact weight equality ((p-q)/p) * (1 / (p * orb s)) = (q/p)^(s+2)
  have hweight_eq : (((p : ℝ) - (q : ℝ)) / (p : ℝ)) * (1 / ((p : ℝ) * orb s)) =
      ((q : ℝ) / (p : ℝ)) ^ (s + 2) := by
    simp only [orb, b1, div_pow]
    have hpmq_ne : (p : ℝ) - (q : ℝ) ≠ 0 := ne_of_gt hpmq_pos
    have hq2 : (q : ℝ) ^ (s + 2) = (q : ℝ) ^ s * (q : ℝ) ^ 2 := pow_add _ _ _
    have hp2 : (p : ℝ) ^ (s + 2) = (p : ℝ) ^ s * (p : ℝ) ^ 2 := pow_add _ _ _
    rw [hq2, hp2]
    field_simp [hqne, hpne, hpmq_ne]
  -- Peel path 0^{s+1} from rest at 1/q
  obtain ⟨err1, herr1_eq, herr1_norm⟩ := applyPChain_peel_zero_path hq hqp hp2q hcop rest f g hfg
  rw [hlen] at herr1_eq herr1_norm
  -- Expand P_op at orb s into d = 0 (going to 1/q) and remainder err2
  set b2 : ℝ := ((p : ℝ) * orb s - 1) / (q : ℝ)
  have hb2_mem : b2 ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)) := by
    have hms := mOf_spec (by omega : 1 ≤ p) (horb_pos s)
    rw [hm_orbs] at hms
    simp only [Nat.cast_one] at hms
    exact ⟨div_pos (by linarith [hms.1]) hqpos,
           (div_le_div_iff_of_pos_right hqpos).mpr (by linarith [hms.2])⟩
  set err2 : ℂ :=
    ((((p : ℝ) * orb s - 1) / ((p : ℝ) * orb s) : ℝ) : ℂ) * eC θlast * f b2
  have hPop_orbs : P_op p q θlast f (orb s) =
      (((1 / ((p : ℝ) * orb s) : ℝ) : ℂ) * f (1 / (q : ℝ))) + err2 := by
    unfold P_op
    rw [hm_orbs, Finset.sum_range_one]
    simp only [Nat.cast_zero, zero_mul, eC_zero, mul_one, Nat.cast_one, one_mul, err2, b2]
    congr 1; push_cast; ring
  have herr2_norm : ‖err2‖ ≤ P0_real p q g (orb s) - (1 / ((p : ℝ) * orb s)) * g (1 / (q : ℝ)) := by
    have hms := mOf_spec (by omega : 1 ≤ p) (horb_pos s)
    rw [hm_orbs] at hms; simp only [Nat.cast_one] at hms
    have hw_nn : 0 ≤ ((p : ℝ) * orb s - 1) / ((p : ℝ) * orb s) :=
      div_nonneg (by linarith [hms.1]) (by positivity)
    unfold err2 P0_real
    rw [hm_orbs]
    simp only [Nat.cast_one, norm_mul, eC_norm, mul_one, Complex.norm_real,
               Real.norm_of_nonneg hw_nn]
    have hfg2 : ‖f b2‖ ≤ g b2 := hfg b2 hb2_mem
    have : (((p : ℝ) * orb s - 1) / ((p : ℝ) * orb s)) * ‖f b2‖ ≤
        (((p : ℝ) * orb s - 1) / ((p : ℝ) * orb s)) * g b2 :=
      mul_le_mul_of_nonneg_left hfg2 hw_nn
    simp only [b2] at this
    linarith
  -- Expand applyPChain (θ0 :: rest) f (1/q)
  have hmain : applyPChain p q (θ0 :: rest) f (1 / (q : ℝ)) =
      (((q : ℝ) / (p : ℝ)) ^ (s + 2) : ℂ) * ((1 : ℂ) + eC θ0) * f (1 / (q : ℝ)) +
      ((q : ℂ) / (p : ℂ)) * err1 +
      ((((p : ℝ) - (q : ℝ)) / (p : ℝ) : ℝ) : ℂ) * eC θ0 * err2 := by
    have hstep0 : applyPChain p q (θ0 :: rest) f (1 / (q : ℝ)) =
        ((q : ℂ) / (p : ℂ)) * applyPChain p q rest f (1 / (q : ℝ)) +
        ((((p : ℝ) - (q : ℝ)) / (p : ℝ) : ℝ) : ℂ) * eC θ0 * applyPChain p q rest f b1 := by
      simp only [applyPChain]
      unfold P_op
      rw [hm1, Finset.sum_range_one]
      simp only [Nat.cast_zero, zero_mul, eC_zero, mul_one, Nat.cast_one, one_mul, hb1_eq]
      have hw1 : (1 : ℂ) / ((p : ℂ) * ((1 / (q : ℝ) : ℝ) : ℂ)) = (q : ℂ) / (p : ℂ) := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hqne, Complex.ofReal_ne_zero.mpr hpne]
      have hw2 : ((p : ℝ) * (1 / (q : ℝ)) - 1) / ((p : ℝ) * (1 / (q : ℝ))) =
          ((p : ℝ) - (q : ℝ)) / (p : ℝ) := by field_simp [hqne, hpne]
      rw [hw1, hw2]
    rw [hstep0, herr1_eq, hpath1_P, hPop_orbs]
    have hwC : ((((p : ℝ) - (q : ℝ)) / (p : ℝ) : ℝ) : ℂ) * ((1 / ((p : ℝ) * orb s) : ℝ) : ℂ) =
        (((q : ℝ) / (p : ℝ)) ^ (s + 2) : ℂ) := by
      rw [← Complex.ofReal_mul, hweight_eq]; push_cast; rfl
    have hpowC : ((q : ℂ) / (p : ℂ)) * ((((q : ℝ) / (p : ℝ)) ^ (s + 1)) : ℂ) =
        (((q : ℝ) / (p : ℝ)) ^ (s + 2) : ℂ) := by
      push_cast; ring
    calc ((q : ℂ) / (p : ℂ)) * ((((q : ℝ) / (p : ℝ)) ^ (s + 1) : ℂ) * f (1 / (q : ℝ)) + err1) +
            ((((p : ℝ) - (q : ℝ)) / (p : ℝ) : ℝ) : ℂ) * eC θ0 *
              (((1 / ((p : ℝ) * orb s) : ℝ) : ℂ) * f (1 / (q : ℝ)) + err2)
        = (((q : ℂ) / (p : ℂ)) * (((q : ℝ) / (p : ℝ)) ^ (s + 1) : ℂ)) * f (1 / (q : ℝ)) +
          (((((p : ℝ) - (q : ℝ)) / (p : ℝ) : ℝ) : ℂ) * ((1 / ((p : ℝ) * orb s) : ℝ) : ℂ)) *
            eC θ0 * f (1 / (q : ℝ)) +
          ((q : ℂ) / (p : ℂ)) * err1 +
          ((((p : ℝ) - (q : ℝ)) / (p : ℝ) : ℝ) : ℂ) * eC θ0 * err2 := by ring
      _ = (((q : ℝ) / (p : ℝ)) ^ (s + 2) : ℂ) * ((1 : ℂ) + eC θ0) * f (1 / (q : ℝ)) +
          ((q : ℂ) / (p : ℂ)) * err1 +
          ((((p : ℝ) - (q : ℝ)) / (p : ℝ) : ℝ) : ℂ) * eC θ0 * err2 := by
        rw [hpowC, hwC]; ring
  -- Expand P0_real^[s+2] g (1/q)
  have hP0_expand : (P0_real p q)^[s + 2] g (1 / (q : ℝ)) =
      ((q : ℝ) / (p : ℝ)) * (P0_real p q)^[s + 1] g (1 / (q : ℝ)) +
      (((p : ℝ) - (q : ℝ)) / (p : ℝ)) * P0_real p q g (orb s) := by
    rw [show s + 2 = (s + 1) + 1 by omega, Function.iterate_succ_apply', P0_real_apply]
    rw [hm1]
    simp only [Nat.cast_one, hb1_eq, hpath1_P0]
    have hw1 : (1 : ℝ) / ((p : ℝ) * (1 / (q : ℝ))) = (q : ℝ) / (p : ℝ) := by field_simp [hqne, hpne]
    have hw2 : ((p : ℝ) * (1 / (q : ℝ)) - 1) / ((p : ℝ) * (1 / (q : ℝ))) =
        ((p : ℝ) - (q : ℝ)) / (p : ℝ) := by field_simp [hqne, hpne]
    rw [hw1, hw2]
  -- Bound ‖1 + eC θ0‖ ≤ 2 * cos (π * δ_*)
  have hcos_le : ‖(1 : ℂ) + eC θ0‖ ≤ 2 * Real.cos (Real.pi * deltaStar p q) := by
    rw [norm_one_add_eC, abs_cos_pi_eq_cos_pi_distInt]
    have hcos_anti : Real.cos (Real.pi * distInt θ0) ≤ Real.cos (Real.pi * deltaStar p q) := by
      apply Real.antitoneOn_cos
      · exact ⟨mul_nonneg Real.pi_pos.le (deltaStar_pos hq).le,
               by nlinarith [deltaStar_le_fifth hq hqp, Real.pi_pos]⟩
      · exact ⟨mul_nonneg Real.pi_pos.le (distInt_nonneg θ0),
               by nlinarith [distInt_le_half θ0, Real.pi_pos]⟩
      · exact mul_le_mul_of_nonneg_left hθ0 Real.pi_pos.le
    linarith
  have hfg1q : ‖f (1 / (q : ℝ))‖ ≤ g (1 / (q : ℝ)) := hfg (1 / (q : ℝ)) ⟨by positivity, le_rfl⟩
  have hcos_nn : 0 ≤ Real.cos (Real.pi * deltaStar p q) := by
    apply Real.cos_nonneg_of_mem_Icc
    have h1 := deltaStar_pos (p := p) hq
    have h2 := deltaStar_le_fifth hq hqp
    constructor <;> nlinarith [Real.pi_pos]
  have hterm0 : ‖(((q : ℝ) / (p : ℝ)) ^ (s + 2) : ℂ) * ((1 : ℂ) + eC θ0) * f (1 / (q : ℝ))‖ ≤
      ((q : ℝ) / (p : ℝ)) ^ (s + 2) * (2 * Real.cos (Real.pi * deltaStar p q)) * g (1 / (q : ℝ)) := by
    rw [norm_mul, norm_mul, norm_pow, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hqpos.le, Real.norm_of_nonneg hppos.le]
    have h1 := mul_le_mul hcos_le hfg1q (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ((q : ℝ) / (p : ℝ)) ^ (s + 2))
    linarith
  have hterm1 : ‖((q : ℂ) / (p : ℂ)) * err1‖ ≤
      ((q : ℝ) / (p : ℝ)) * ((P0_real p q)^[s + 1] g (1 / (q : ℝ)) -
        ((q : ℝ) / (p : ℝ)) ^ (s + 1) * g (1 / (q : ℝ))) := by
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left herr1_norm (by positivity)
  have hterm2 : ‖((((p : ℝ) - (q : ℝ)) / (p : ℝ) : ℝ) : ℂ) * eC θ0 * err2‖ ≤
      (((p : ℝ) - (q : ℝ)) / (p : ℝ)) *
        (P0_real p q g (orb s) - (1 / ((p : ℝ) * orb s)) * g (1 / (q : ℝ))) := by
    rw [norm_mul, norm_mul, eC_norm, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hpmq_pos.le hppos.le)]
    exact mul_le_mul_of_nonneg_left herr2_norm (div_nonneg hpmq_pos.le hppos.le)
  rw [hmain]
  have htri : ‖(((q : ℝ) / (p : ℝ)) ^ (s + 2) : ℂ) * ((1 : ℂ) + eC θ0) * f (1 / (q : ℝ)) +
          ((q : ℂ) / (p : ℂ)) * err1 +
          ((((p : ℝ) - (q : ℝ)) / (p : ℝ) : ℝ) : ℂ) * eC θ0 * err2‖ ≤
      ‖(((q : ℝ) / (p : ℝ)) ^ (s + 2) : ℂ) * ((1 : ℂ) + eC θ0) * f (1 / (q : ℝ))‖ +
      ‖((q : ℂ) / (p : ℂ)) * err1‖ +
      ‖((((p : ℝ) - (q : ℝ)) / (p : ℝ) : ℝ) : ℂ) * eC θ0 * err2‖ := by
    have h1 := norm_add_le
      ((((q : ℝ) / (p : ℝ)) ^ (s + 2) : ℂ) * ((1 : ℂ) + eC θ0) * f (1 / (q : ℝ)) + ((q : ℂ) / (p : ℂ)) * err1)
      (((((p : ℝ) - (q : ℝ)) / (p : ℝ) : ℝ) : ℂ) * eC θ0 * err2)
    have h2 := norm_add_le
      ((((q : ℝ) / (p : ℝ)) ^ (s + 2) : ℂ) * ((1 : ℂ) + eC θ0) * f (1 / (q : ℝ)))
      (((q : ℂ) / (p : ℂ)) * err1)
    linarith
  have hpow : ((q : ℝ) / (p : ℝ)) * ((q : ℝ) / (p : ℝ)) ^ (s + 1) =
      ((q : ℝ) / (p : ℝ)) ^ (s + 2) := by ring
  calc ‖(((q : ℝ) / (p : ℝ)) ^ (s + 2) : ℂ) * ((1 : ℂ) + eC θ0) * f (1 / (q : ℝ)) +
          ((q : ℂ) / (p : ℂ)) * err1 +
          ((((p : ℝ) - (q : ℝ)) / (p : ℝ) : ℝ) : ℂ) * eC θ0 * err2‖
      ≤ ‖(((q : ℝ) / (p : ℝ)) ^ (s + 2) : ℂ) * ((1 : ℂ) + eC θ0) * f (1 / (q : ℝ))‖ +
        ‖((q : ℂ) / (p : ℂ)) * err1‖ +
        ‖((((p : ℝ) - (q : ℝ)) / (p : ℝ) : ℝ) : ℂ) * eC θ0 * err2‖ := htri
    _ ≤ ((q : ℝ) / (p : ℝ)) ^ (s + 2) * (2 * Real.cos (Real.pi * deltaStar p q)) * g (1 / (q : ℝ)) +
        ((q : ℝ) / (p : ℝ)) * ((P0_real p q)^[s + 1] g (1 / (q : ℝ)) -
          ((q : ℝ) / (p : ℝ)) ^ (s + 1) * g (1 / (q : ℝ))) +
        (((p : ℝ) - (q : ℝ)) / (p : ℝ)) *
          (P0_real p q g (orb s) - (1 / ((p : ℝ) * orb s)) * g (1 / (q : ℝ))) := by
        linarith
    _ = (P0_real p q)^[s + 2] g (1 / (q : ℝ)) -
        2 * ((q : ℝ) / (p : ℝ)) ^ (s + 2) * (1 - Real.cos (Real.pi * deltaStar p q)) *
          g (1 / (q : ℝ)) := by
        rw [hP0_expand]
        linear_combination - g (1 / (q : ℝ)) * hpow - g (1 / (q : ℝ)) * hweight_eq

/-! ### Case 2 (`2q ≤ p < q^2`): Exact `D`-Branch Dirichlet Kernel Core Diamond -/

/-- Monotonicity helper: `sin(D x) cos x - D cos(D x) sin x ≥ 0` on `[0, π / D]`. -/
lemma dirichlet_deriv_aux {D : ℕ} (hD : 2 ≤ D) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / (D : ℝ)) :
    (D : ℝ) * Real.cos ((D : ℝ) * x) * Real.sin x ≤ Real.sin ((D : ℝ) * x) * Real.cos x := by
  let h : ℝ → ℝ := fun t => Real.sin ((D : ℝ) * t) * Real.cos t - (D : ℝ) * Real.cos ((D : ℝ) * t) * Real.sin t
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / (D : ℝ)),
      HasDerivAt h (((D : ℝ) ^ 2 - 1) * Real.sin ((D : ℝ) * t) * Real.sin t) t := by
    intro t _
    have hmul : HasDerivAt (fun t : ℝ => (D : ℝ) * t) ((D : ℝ) * 1) t :=
      (hasDerivAt_id t).const_mul (D : ℝ)
    have hd1 : HasDerivAt (fun t : ℝ => Real.sin ((D : ℝ) * t)) (Real.cos ((D : ℝ) * t) * ((D : ℝ) * 1)) t :=
      hmul.sin
    have hd2 : HasDerivAt (fun t : ℝ => Real.cos ((D : ℝ) * t)) (-Real.sin ((D : ℝ) * t) * ((D : ℝ) * 1)) t :=
      hmul.cos
    have hfull := (hd1.mul (Real.hasDerivAt_cos t)).sub
      ((hd2.const_mul (D : ℝ)).mul (Real.hasDerivAt_sin t))
    convert hfull using 1
    ring
  have hmono : MonotoneOn h (Set.Icc (0 : ℝ) (Real.pi / (D : ℝ))) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hderiv t ht').deriv]
      have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
      have hD2 : 0 ≤ (D : ℝ) ^ 2 - 1 := by
        have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
        nlinarith
      have hs1 : 0 ≤ Real.sin ((D : ℝ) * t) := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hDpos.le ht'.1)
        exact (le_div_iff₀' hDpos).mp ht'.2
      have hs2 : 0 ≤ Real.sin t := by
        apply Real.sin_nonneg_of_nonneg_of_le_pi ht'.1
        have : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
        exact le_trans ht'.2 (div_le_self Real.pi_pos.le this)
      exact mul_nonneg (mul_nonneg hD2 hs1) hs2
  have h0 : h 0 ≤ h x := hmono ⟨le_rfl, by positivity⟩ ⟨hx0, hx1⟩ hx0
  simp only [h, mul_zero, Real.sin_zero, zero_mul, sub_zero] at h0
  linarith

/-- Lower bound `sin y ≥ (3 √3 / (2 π)) * y` on `[0, π / 3]` by concavity of `sin`. -/
lemma sin_ge_chord_pi_div_three {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ Real.pi / 3) :
    (3 * Real.sqrt 3 / (2 * Real.pi)) * y ≤ Real.sin y := by
  have hpi3_pos : 0 < Real.pi / 3 := by positivity
  set t : ℝ := y / (Real.pi / 3)
  have ht0 : 0 ≤ t := div_nonneg hy0 hpi3_pos.le
  have ht1 : t ≤ 1 := (div_le_one hpi3_pos).mpr hy1
  have hconc := strictConcaveOn_sin_Icc.concaveOn.2
    ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpi3_pos.le, by linarith [Real.pi_pos]⟩
    (by linarith : 0 ≤ 1 - t) ht0 (by ring)
  have hcomb : (1 - t) • (0 : ℝ) + t • (Real.pi / 3) = y := by
    simp only [smul_eq_mul, mul_zero, zero_add, t]
    exact div_mul_cancel₀ y (ne_of_gt hpi3_pos)
  rw [hcomb, Real.sin_zero, Real.sin_pi_div_three] at hconc
  simp only [smul_eq_mul, mul_zero, zero_add, t] at hconc
  calc (3 * Real.sqrt 3 / (2 * Real.pi)) * y
      = y / (Real.pi / 3) * (Real.sqrt 3 / 2) := by
          field_simp [ne_of_gt Real.pi_pos]
    _ ≤ Real.sin y := hconc

/-- Full `D`-branch Dirichlet kernel upper bound for `D ≥ 2` and `D * δ_* < 1 / 3`. -/
lemma dirichlet_kernel_bound {D : ℕ} (hD : 2 ≤ D) {δ θ : ℝ}
    (hδ0 : 0 < δ) (hDδ : (D : ℝ) * δ < 1 / 3) (hθ : δ ≤ distInt θ) :
    ‖∑ d ∈ Finset.range D, eC ((d : ℝ) * θ)‖ ≤
      Real.sin (Real.pi * (D : ℝ) * δ) / Real.sin (Real.pi * δ) := by
  set u := distInt θ
  have hu_ge : δ ≤ u := hθ
  have hu_le : u ≤ 1 / 2 := distInt_le_half θ
  have hu_pos : 0 < u := lt_of_lt_of_le hδ0 hu_ge
  have heC_ne : eC θ ≠ 1 := by
    intro h1
    obtain ⟨n, hn⟩ := (eC_eq_one_iff θ).mp h1
    have hle : distInt θ ≤ |θ - (n : ℝ)| := distInt_le_abs_sub θ n
    have hzero : |θ - (n : ℝ)| = 0 := by rw [hn, sub_self, abs_zero]
    linarith [distInt_nonneg θ, hu_pos]
  rw [norm_geom_eC D θ heC_ne, abs_sin_pi_nat_mul_eq D θ, abs_sin_pi_eq_sin_pi_distInt θ]
  change |Real.sin (Real.pi * (D : ℝ) * u)| / Real.sin (Real.pi * u) ≤
    Real.sin (Real.pi * (D : ℝ) * δ) / Real.sin (Real.pi * δ)
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hDge2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hsin_u_pos : 0 < Real.sin (Real.pi * u) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu_pos) (by nlinarith [Real.pi_pos])
  have hsin_δ_pos : 0 < Real.sin (Real.pi * δ) := by
    have hδ_lt : δ < 1 / 2 := by nlinarith
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hδ0) (by nlinarith [Real.pi_pos])
  rcases le_or_gt u (1 / (D : ℝ)) with hu_small | hu_large
  · -- Subcase A: u ∈ [δ, 1 / D], where sin(π D t) / sin(π t) is antitone
    have hsinDu_nn : 0 ≤ Real.sin (Real.pi * (D : ℝ) * u) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      have : (D : ℝ) * u ≤ 1 := (le_div_iff₀' hDpos).mp (by simpa [one_div] using hu_small)
      nlinarith [Real.pi_pos]
    rw [abs_of_nonneg hsinDu_nn]
    let g : ℝ → ℝ := fun t => Real.sin (Real.pi * (D : ℝ) * t) / Real.sin (Real.pi * t)
    have hderiv : ∀ t ∈ Set.Icc δ (1 / (D : ℝ)),
        HasDerivAt g
          ((Real.pi * ((D : ℝ) * Real.cos (Real.pi * (D : ℝ) * t) * Real.sin (Real.pi * t) -
            Real.sin (Real.pi * (D : ℝ) * t) * Real.cos (Real.pi * t))) /
            (Real.sin (Real.pi * t)) ^ 2) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hδ0 ht.1
      have ht_le_half : t ≤ 1 / 2 := le_trans ht.2 (one_div_le_one_div_of_le (by norm_num) hDge2)
      have hsne : Real.sin (Real.pi * t) ≠ 0 :=
        ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht_pos)
          (by nlinarith [Real.pi_pos]))
      have hd1 : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * (D : ℝ) * t))
          (Real.cos (Real.pi * (D : ℝ) * t) * (Real.pi * (D : ℝ) * 1)) t :=
        ((hasDerivAt_id t).const_mul (Real.pi * (D : ℝ))).sin
      have hd2 : HasDerivAt (fun t : ℝ => Real.sin (Real.pi * t))
          (Real.cos (Real.pi * t) * (Real.pi * 1)) t :=
        ((hasDerivAt_id t).const_mul Real.pi).sin
      convert hd1.div hd2 hsne using 1
      ring
    have hanti : AntitoneOn g (Set.Icc δ (1 / (D : ℝ))) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [(hderiv t ht').deriv]
        apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
        have hpi_t_le : Real.pi * t ≤ Real.pi / (D : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left ht'.2 Real.pi_pos.le
          have h2 : Real.pi * (1 / (D : ℝ)) = Real.pi / (D : ℝ) := by ring
          linarith
        have haux := dirichlet_deriv_aux hD (mul_nonneg Real.pi_pos.le (lt_of_lt_of_le hδ0 ht'.1).le)
          hpi_t_le
        have hmul_eq : (D : ℝ) * (Real.pi * t) = Real.pi * (D : ℝ) * t := by ring
        rw [hmul_eq] at haux
        nlinarith [Real.pi_pos]
    have hδ_le_invD : δ ≤ 1 / (D : ℝ) := le_trans hu_ge hu_small
    exact hanti ⟨le_rfl, hδ_le_invD⟩ ⟨hu_ge, hu_small⟩ hu_ge
  · -- Subcase B: u ∈ (1/D, 1/2]: |sin(πDu)|/sin(πu) ≤ 1/sin(π/D) ≤ D/2 < (3√3/(2π)) D ≤ sin(πDδ)/sin(πδ)
    have hsin_piD_le : Real.sin (Real.pi / (D : ℝ)) ≤ Real.sin (Real.pi * u) := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · linarith [show 0 < Real.pi / (D : ℝ) by positivity, Real.pi_pos]
      · nlinarith [Real.pi_pos]
      · have h1 := mul_le_mul_of_nonneg_left (le_of_lt hu_large) Real.pi_pos.le
        have h2 : Real.pi / (D : ℝ) = Real.pi * (1 / (D : ℝ)) := by ring
        linarith
    have hsin_piD_ge : 2 / (D : ℝ) ≤ Real.sin (Real.pi / (D : ℝ)) := by
      have hle_half : Real.pi / (D : ℝ) ≤ Real.pi / 2 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by exact_mod_cast hD)
      have hm := Real.mul_le_sin (by positivity) hle_half
      have heq : 2 / Real.pi * (Real.pi / (D : ℝ)) = 2 / (D : ℝ) := by
        field_simp [ne_of_gt Real.pi_pos]
      rwa [heq] at hm
    have hlhs : |Real.sin (Real.pi * (D : ℝ) * u)| / Real.sin (Real.pi * u) ≤ (D : ℝ) / 2 := by
      calc |Real.sin (Real.pi * (D : ℝ) * u)| / Real.sin (Real.pi * u)
          ≤ 1 / Real.sin (Real.pi * u) :=
            div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hsin_u_pos.le
        _ ≤ 1 / (2 / (D : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) (le_trans hsin_piD_ge hsin_piD_le)
        _ = (D : ℝ) / 2 := by field_simp
    have hrhs_chord : (3 * Real.sqrt 3 / (2 * Real.pi)) * (Real.pi * (D : ℝ) * δ) ≤
        Real.sin (Real.pi * (D : ℝ) * δ) :=
      sin_ge_chord_pi_div_three (by positivity) (by nlinarith [Real.pi_pos])
    have hsin_δ_le : Real.sin (Real.pi * δ) ≤ Real.pi * δ :=
      Real.sin_le (by positivity)
    have hrhs : (3 * Real.sqrt 3 / (2 * Real.pi)) * (D : ℝ) ≤
        Real.sin (Real.pi * (D : ℝ) * δ) / Real.sin (Real.pi * δ) := by
      rw [le_div_iff₀ hsin_δ_pos]
      have h1 : (3 * Real.sqrt 3 / (2 * Real.pi)) * (D : ℝ) * Real.sin (Real.pi * δ) ≤
          (3 * Real.sqrt 3 / (2 * Real.pi)) * (D : ℝ) * (Real.pi * δ) :=
        mul_le_mul_of_nonneg_left hsin_δ_le (by positivity)
      have h2 : (3 * Real.sqrt 3 / (2 * Real.pi)) * (D : ℝ) * (Real.pi * δ) =
          (3 * Real.sqrt 3 / (2 * Real.pi)) * (Real.pi * (D : ℝ) * δ) := by ring
      linarith
    have hconst : (1 : ℝ) / 2 ≤ 3 * Real.sqrt 3 / (2 * Real.pi) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hsqrt3 : (5 : ℝ) / 3 ≤ Real.sqrt 3 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      nlinarith
    calc |Real.sin (Real.pi * (D : ℝ) * u)| / Real.sin (Real.pi * u)
        ≤ (D : ℝ) / 2 := hlhs
      _ = (1 / 2) * (D : ℝ) := by ring
      _ ≤ (3 * Real.sqrt 3 / (2 * Real.pi)) * (D : ℝ) :=
          mul_le_mul_of_nonneg_right hconst hDpos.le
      _ ≤ Real.sin (Real.pi * (D : ℝ) * δ) / Real.sin (Real.pi * δ) := hrhs

/-- **Core Diamond (Case 2: `2q ≤ p < q^2`, full `D`-branch Dirichlet kernel)** at `b = 1/q`. -/
theorem core_diamond_case2 {p q : ℕ} (hq : 2 ≤ q) (h2qp : 2 * q ≤ p) (hpq2 : p < q ^ 2)
    (hcop : Nat.Coprime p q) (θ0 : ℝ) (hθ0 : deltaStar p q ≤ distInt θ0)
    (f : ℝ → ℂ) (g : ℝ → ℝ)
    (hfg : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)), ‖f x‖ ≤ g x) :
    ‖applyPChain p q [θ0] f (1 / (q : ℝ))‖ ≤
      (P0_real p q)^[d_core p q] g (1 / (q : ℝ)) - kappa_pq p q * g (1 / (q : ℝ)) := by
  have hnot : ¬ (p < 2 * q) := by omega
  have hqp : q < p := by omega
  have hq3 : 3 ≤ q := by nlinarith
  have hD2 : 2 ≤ D_pq p q := Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
  have hd_eq : d_core p q = 1 := by unfold d_core; simp [hnot]
  have hκ_eq : kappa_pq p q =
      ((q : ℝ) / (p : ℝ)) *
        ((D_pq p q : ℝ) -
          Real.sin (Real.pi * (D_pq p q : ℝ) * deltaStar p q) /
          Real.sin (Real.pi * deltaStar p q)) := by
    unfold kappa_pq; simp [hnot]
  rw [hd_eq, hκ_eq]
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have hppos : (0 : ℝ) < (p : ℝ) := cast_p_pos hq hqp
  have hDδ : (D_pq p q : ℝ) * deltaStar p q < 1 / 3 := by
    unfold deltaStar
    have hDb := (D_pq_bounds hq hqp hpq2 hcop).2.2.1
    have hDbR : (q : ℝ) * (D_pq p q : ℝ) < (p : ℝ) := by exact_mod_cast hDb
    have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hdir := dirichlet_kernel_bound hD2 (deltaStar_pos hq) hDδ hθ0
  have hmD : mOf p (1 / (q : ℝ)) = D_pq p q := mOf_one_div_q hq hqp hpq2 hcop
  have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
  have hpne : (p : ℝ) ≠ 0 := ne_of_gt hppos
  have h1q : (1 / (q : ℝ)) ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)) := ⟨by positivity, le_rfl⟩
  have hms := mOf_spec (by omega : 1 ≤ p) h1q.1
  set brem : ℝ := ((p : ℝ) * (1 / (q : ℝ)) - (D_pq p q : ℝ)) / (q : ℝ)
  have hbrem_mem : brem ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)) := by
    rw [hmD] at hms
    exact ⟨div_pos (by linarith [hms.1]) hqpos,
           (div_le_div_iff_of_pos_right hqpos).mpr (by linarith [hms.2])⟩
  have hPop : applyPChain p q [θ0] f (1 / (q : ℝ)) =
      ((q : ℂ) / (p : ℂ)) * (∑ d ∈ Finset.range (D_pq p q), eC ((d : ℝ) * θ0)) * f (1 / (q : ℝ)) +
      ((((p : ℝ) * (1 / (q : ℝ)) - (D_pq p q : ℝ)) / ((p : ℝ) * (1 / (q : ℝ))) : ℝ) : ℂ) *
        eC ((D_pq p q : ℝ) * θ0) * f brem := by
    simp only [applyPChain]
    unfold P_op
    rw [hmD]
    congr 1
    symm
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hw : (1 : ℂ) / ((p : ℂ) * ((1 / (q : ℝ) : ℝ) : ℂ)) = (q : ℂ) / (p : ℂ) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hqne, Complex.ofReal_ne_zero.mpr hpne]
    rw [hw]
  have hP0 : (P0_real p q)^[1] g (1 / (q : ℝ)) =
      ((q : ℝ) / (p : ℝ)) * (D_pq p q : ℝ) * g (1 / (q : ℝ)) +
      (((p : ℝ) * (1 / (q : ℝ)) - (D_pq p q : ℝ)) / ((p : ℝ) * (1 / (q : ℝ)))) * g brem := by
    simp only [Function.iterate_one]
    unfold P0_real
    rw [hmD]
    congr 1
    field_simp [hqne, hpne]
  have hwrem_nn : 0 ≤ ((p : ℝ) * (1 / (q : ℝ)) - (D_pq p q : ℝ)) / ((p : ℝ) * (1 / (q : ℝ))) := by
    rw [hmD] at hms
    exact div_nonneg (by linarith [hms.1]) (by positivity)
  have hδpos := deltaStar_pos (p := p) hq
  have hsin_nn : 0 ≤ Real.sin (Real.pi * (D_pq p q : ℝ) * deltaStar p q) /
      Real.sin (Real.pi * deltaStar p q) := by
    apply div_nonneg
    · apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      nlinarith [Real.pi_pos]
    · apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      nlinarith [deltaStar_le_fifth hq hqp, Real.pi_pos]
  rw [hPop, hP0]
  have ht1 : ‖((q : ℂ) / (p : ℂ)) * (∑ d ∈ Finset.range (D_pq p q), eC ((d : ℝ) * θ0)) *
        f (1 / (q : ℝ))‖ ≤
      ((q : ℝ) / (p : ℝ)) *
        (Real.sin (Real.pi * (D_pq p q : ℝ) * deltaStar p q) / Real.sin (Real.pi * deltaStar p q)) *
        g (1 / (q : ℝ)) := by
    rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have h1 := mul_le_mul hdir (hfg (1 / (q : ℝ)) h1q) (norm_nonneg _) hsin_nn
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (q : ℝ) / (p : ℝ))
    linarith
  have ht2 : ‖((((p : ℝ) * (1 / (q : ℝ)) - (D_pq p q : ℝ)) / ((p : ℝ) * (1 / (q : ℝ))) : ℝ) : ℂ) *
        eC ((D_pq p q : ℝ) * θ0) * f brem‖ ≤
      (((p : ℝ) * (1 / (q : ℝ)) - (D_pq p q : ℝ)) / ((p : ℝ) * (1 / (q : ℝ)))) * g brem := by
    rw [norm_mul, norm_mul, eC_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hwrem_nn]
    exact mul_le_mul_of_nonneg_left (hfg brem hbrem_mem) hwrem_nn
  calc ‖((q : ℂ) / (p : ℂ)) * (∑ d ∈ Finset.range (D_pq p q), eC ((d : ℝ) * θ0)) * f (1 / (q : ℝ)) +
          ((((p : ℝ) * (1 / (q : ℝ)) - (D_pq p q : ℝ)) / ((p : ℝ) * (1 / (q : ℝ))) : ℝ) : ℂ) *
            eC ((D_pq p q : ℝ) * θ0) * f brem‖
      ≤ ‖((q : ℂ) / (p : ℂ)) * (∑ d ∈ Finset.range (D_pq p q), eC ((d : ℝ) * θ0)) * f (1 / (q : ℝ))‖ +
        ‖((((p : ℝ) * (1 / (q : ℝ)) - (D_pq p q : ℝ)) / ((p : ℝ) * (1 / (q : ℝ))) : ℝ) : ℂ) *
          eC ((D_pq p q : ℝ) * θ0) * f brem‖ := norm_add_le _ _
    _ ≤ ((q : ℝ) / (p : ℝ)) *
          (Real.sin (Real.pi * (D_pq p q : ℝ) * deltaStar p q) / Real.sin (Real.pi * deltaStar p q)) *
          g (1 / (q : ℝ)) +
        (((p : ℝ) * (1 / (q : ℝ)) - (D_pq p q : ℝ)) / ((p : ℝ) * (1 / (q : ℝ)))) * g brem :=
        add_le_add ht1 ht2
    _ = ((q : ℝ) / (p : ℝ)) * (D_pq p q : ℝ) * g (1 / (q : ℝ)) +
        (((p : ℝ) * (1 / (q : ℝ)) - (D_pq p q : ℝ)) / ((p : ℝ) * (1 / (q : ℝ)))) * g brem -
        ((q : ℝ) / (p : ℝ)) *
          ((D_pq p q : ℝ) -
            Real.sin (Real.pi * (D_pq p q : ℝ) * deltaStar p q) /
            Real.sin (Real.pi * deltaStar p q)) * g (1 / (q : ℝ)) := by ring

/-- Unified core diamond theorem for ALL coprime `2 ≤ q < p < q^2`. -/
theorem core_diamond_all_pq {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2)
    (hcop : Nat.Coprime p q) (θs : List ℝ)
    (hlen : θs.length = d_core p q) (hθ0 : deltaStar p q ≤ distInt (θs.getD 0 0))
    (f : ℝ → ℂ) (g : ℝ → ℝ)
    (hfg : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)), ‖f x‖ ≤ g x) :
    ‖applyPChain p q θs f (1 / (q : ℝ))‖ ≤
      (P0_real p q)^[d_core p q] g (1 / (q : ℝ)) - kappa_pq p q * g (1 / (q : ℝ)) := by
  by_cases hp2q : p < 2 * q
  · rcases θs with _ | ⟨θ0, rest⟩
    · unfold d_core at hlen; simp [hp2q] at hlen
    · unfold d_core at hlen; simp only [hp2q, ↓reduceIte, List.length_cons] at hlen
      have hlen' : rest.length = s_pq p q + 1 := by omega
      simp only [List.getD_cons_zero] at hθ0
      exact core_diamond_case1 hq hqp hp2q hcop θ0 rest hlen' hθ0 f g hfg
  · rcases θs with _ | ⟨θ0, rest⟩
    · unfold d_core at hlen; simp [hp2q] at hlen
    · unfold d_core at hlen; simp only [hp2q, ↓reduceIte, List.length_cons] at hlen
      have hnil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp only [List.getD_cons_zero] at hθ0
      exact core_diamond_case2 hq (by omega) hpq2 hcop θ0 hθ0 f g hfg

/-- Bounds `0 < κ_{p,q} < 2 / 5` across both cases. -/
lemma kappa_pq_bounds {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2)
    (hcop : Nat.Coprime p q) :
    0 < kappa_pq p q ∧ kappa_pq p q < 2 / 5 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have hppos : (0 : ℝ) < (p : ℝ) := cast_p_pos hq hqp
  have hδ0 := deltaStar_pos (p := p) hq
  have hδ5 := deltaStar_le_fifth hq hqp
  by_cases hp2q : p < 2 * q
  · unfold kappa_pq
    simp only [hp2q, ↓reduceIte]
    have hcos_lt1 : Real.cos (Real.pi * deltaStar p q) < 1 := by
      have h1 : Real.cos (Real.pi * deltaStar p q) < Real.cos 0 := by
        apply Real.strictAntiOn_cos
        · exact ⟨le_rfl, Real.pi_pos.le⟩
        · exact ⟨by positivity, by nlinarith [Real.pi_pos]⟩
        · exact mul_pos Real.pi_pos hδ0
      simpa using h1
    have hcos_ge : (4 : ℝ) / 5 < Real.cos (Real.pi * deltaStar p q) := by
      have hge5 : Real.cos (Real.pi / 5) ≤ Real.cos (Real.pi * deltaStar p q) := by
        apply Real.antitoneOn_cos
        · exact ⟨by positivity, by nlinarith [Real.pi_pos]⟩
        · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
        · nlinarith [Real.pi_pos]
      rw [Real.cos_pi_div_five] at hge5
      have hsqrt5 : (11 : ℝ) / 5 < Real.sqrt 5 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    have hpow_pos : 0 < ((q : ℝ) / (p : ℝ)) ^ d_core p q := by positivity
    have hpow_le1 : ((q : ℝ) / (p : ℝ)) ^ d_core p q ≤ 1 := by
      apply pow_le_one₀ (by positivity)
      rw [div_le_one hppos]
      exact_mod_cast le_of_lt hqp
    constructor
    · exact mul_pos (mul_pos (by norm_num) hpow_pos) (by linarith)
    · nlinarith
  · unfold kappa_pq
    simp only [hp2q, ↓reduceIte]
    have hq3 : 3 ≤ q := by nlinarith
    have hD2 : 2 ≤ D_pq p q := Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
    have hDpos : (0 : ℝ) < (D_pq p q : ℝ) := by exact_mod_cast (by omega : 0 < D_pq p q)
    have hDδ : (D_pq p q : ℝ) * deltaStar p q < 1 / 3 := by
      unfold deltaStar
      have hDb := (D_pq_bounds hq hqp hpq2 hcop).2.2.1
      have hDbR : (q : ℝ) * (D_pq p q : ℝ) < (p : ℝ) := by exact_mod_cast hDb
      have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hsin_δ_pos : 0 < Real.sin (Real.pi * deltaStar p q) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hδ0) (by nlinarith [Real.pi_pos])
    constructor
    · -- Positivity: sin(π D δ) < D sin(π δ)
      have hlt : Real.sin (Real.pi * (D_pq p q : ℝ) * deltaStar p q) <
          (D_pq p q : ℝ) * Real.sin (Real.pi * deltaStar p q) := by
        have hsin_mul_lt : ∀ (n : ℕ), 2 ≤ n → ∀ x : ℝ, 0 < x → (n : ℝ) * x < Real.pi →
            Real.sin ((n : ℝ) * x) < (n : ℝ) * Real.sin x := by
          intro n hn
          induction n with
          | zero => omega
          | succ n ih =>
            intro x hx0 hxn
            rcases eq_or_lt_of_le (by omega : 1 ≤ n) with rfl | hn2
            · push_cast at hxn ⊢
              have hsinx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith)
              have hcosx : Real.cos x < 1 := by
                have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
                  ⟨hx0.le, by linarith⟩ hx0
                simpa using h
              rw [Real.sin_two_mul]
              nlinarith
            · have hrec : ((n + 1 : ℕ) : ℝ) * x = (n : ℝ) * x + x := by push_cast; ring
              rw [hrec, Real.sin_add, Nat.cast_succ, add_mul, one_mul]
              have hih := ih (by omega) x hx0 (by push_cast at hxn; linarith)
              have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
              have hsin_nx_pos : 0 < Real.sin ((n : ℝ) * x) :=
                Real.sin_pos_of_pos_of_lt_pi (mul_pos hn_pos hx0) (by push_cast at hxn; linarith)
              have hsin_x_pos : 0 < Real.sin x :=
                Real.sin_pos_of_pos_of_lt_pi hx0 (by
                  have : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 1)
                  nlinarith)
              have hcosx_le : Real.cos x ≤ 1 := Real.cos_le_one x
              have hcosnx_le : Real.cos ((n : ℝ) * x) ≤ 1 := Real.cos_le_one _
              nlinarith
        have h := hsin_mul_lt (D_pq p q) hD2 (Real.pi * deltaStar p q)
          (mul_pos Real.pi_pos hδ0) (by nlinarith [Real.pi_pos])
        simpa [mul_assoc, mul_left_comm] using h
      have hdiff_pos : 0 < (D_pq p q : ℝ) -
          Real.sin (Real.pi * (D_pq p q : ℝ) * deltaStar p q) / Real.sin (Real.pi * deltaStar p q) := by
        rw [sub_pos, div_lt_iff₀ hsin_δ_pos]
        exact hlt
      exact mul_pos (by positivity) hdiff_pos
    · -- Upper bound < 2/5 via chord bound sin(π D δ) ≥ (3√3/(2π)) (π D δ)
      have hchord := sin_ge_chord_pi_div_three (y := Real.pi * (D_pq p q : ℝ) * deltaStar p q)
        (by positivity) (by nlinarith [Real.pi_pos])
      have hsin_le := Real.sin_le (mul_nonneg Real.pi_pos.le hδ0.le)
      have hratio : (3 * Real.sqrt 3 / (2 * Real.pi)) * (D_pq p q : ℝ) ≤
          Real.sin (Real.pi * (D_pq p q : ℝ) * deltaStar p q) / Real.sin (Real.pi * deltaStar p q) := by
        rw [le_div_iff₀ hsin_δ_pos]
        have h1 : (3 * Real.sqrt 3 / (2 * Real.pi)) * (D_pq p q : ℝ) * Real.sin (Real.pi * deltaStar p q) ≤
            (3 * Real.sqrt 3 / (2 * Real.pi)) * (D_pq p q : ℝ) * (Real.pi * deltaStar p q) :=
          mul_le_mul_of_nonneg_left hsin_le (by positivity)
        have h2 : (3 * Real.sqrt 3 / (2 * Real.pi)) * (D_pq p q : ℝ) * (Real.pi * deltaStar p q) =
            (3 * Real.sqrt 3 / (2 * Real.pi)) * (Real.pi * (D_pq p q : ℝ) * deltaStar p q) := by ring
        linarith
      have hconst : (3 : ℝ) / 5 < 3 * Real.sqrt 3 / (2 * Real.pi) := by
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
        have hsqrt3 : (17 : ℝ) / 10 < Real.sqrt 3 := by
          rw [Real.lt_sqrt (by norm_num)]; norm_num
        have hpi4 : Real.pi < 4 := Real.pi_lt_four
        nlinarith
      have hDq_lt_p : ((q : ℝ) / (p : ℝ)) * (D_pq p q : ℝ) < 1 := by
        have hDb := (D_pq_bounds hq hqp hpq2 hcop).2.2.1
        have hDbR : (q : ℝ) * (D_pq p q : ℝ) < (p : ℝ) := by exact_mod_cast hDb
        rw [div_mul_eq_mul_div, div_lt_one hppos]
        exact hDbR
      have hdiff_lt : (D_pq p q : ℝ) -
          Real.sin (Real.pi * (D_pq p q : ℝ) * deltaStar p q) / Real.sin (Real.pi * deltaStar p q) <
          (2 / 5) * (D_pq p q : ℝ) := by nlinarith
      calc ((q : ℝ) / (p : ℝ)) *
            ((D_pq p q : ℝ) -
              Real.sin (Real.pi * (D_pq p q : ℝ) * deltaStar p q) /
              Real.sin (Real.pi * deltaStar p q))
          < ((q : ℝ) / (p : ℝ)) * ((2 / 5) * (D_pq p q : ℝ)) :=
            mul_lt_mul_of_pos_left hdiff_lt (by positivity)
        _ = (2 / 5) * (((q : ℝ) / (p : ℝ)) * (D_pq p q : ℝ)) := by ring
        _ < (2 / 5) * 1 := mul_lt_mul_of_pos_left hDq_lt_p (by norm_num)
        _ = 2 / 5 := mul_one _

lemma S_pq_bounds {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2)
    (hcop : Nat.Coprime p q) :
    0 < S_pq p q ∧ S_pq p q < 2 / 5 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have hppos : (0 : ℝ) < (p : ℝ) := cast_p_pos hq hqp
  have hκ := kappa_pq_bounds hq hqp hpq2 hcop
  have hDb := D_pq_bounds hq hqp hpq2 hcop
  have hphit_pos : 0 < p_hit p q := by
    unfold p_hit
    have hDpos : (0 : ℝ) < (D_pq p q : ℝ) := by exact_mod_cast (by omega : 0 < D_pq p q)
    positivity
  have hphit_lt1 : p_hit p q < 1 := by
    unfold p_hit
    have h1 : (q : ℝ) / (p : ℝ) < 1 := (div_lt_one hppos).mpr (by exact_mod_cast hqp)
    have h2 : ((D_pq p q : ℝ) * (q : ℝ)) / (p : ℝ) ≤ 1 := by
      rw [div_le_one hppos]
      have : (q : ℝ) * (D_pq p q : ℝ) < (p : ℝ) := by exact_mod_cast hDb.2.2.1
      linarith
    have h3 : (((D_pq p q : ℝ) * (q : ℝ)) / (p : ℝ)) ^ (m_pre p q - 1) ≤ 1 :=
      pow_le_one₀ (by positivity) h2
    have h1_pos : 0 < (q : ℝ) / (p : ℝ) := div_pos hqpos hppos
    have h3_nn : 0 ≤ (((D_pq p q : ℝ) * (q : ℝ)) / (p : ℝ)) ^ (m_pre p q - 1) := by positivity
    nlinarith
  unfold S_pq
  exact ⟨mul_pos hκ.1 hphit_pos, by nlinarith⟩

/-! ### Pre-Hitting Probability & Universal Closed-Form Contraction `1 - S / 16` -/

/-- Point-mass indicator at `1 / q`. -/
noncomputable def indQ (q : ℕ) (x : ℝ) : ℝ :=
  if x = 1 / (q : ℝ) then 1 else 0

lemma indQ_nonneg (q : ℕ) (x : ℝ) : 0 ≤ indQ q x := by
  unfold indQ; split_ifs <;> norm_num

lemma P0_real_iter_nonneg {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) (n : ℕ)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)), 0 ≤ f x)
    {b : ℝ} (hb : b ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ))) :
    0 ≤ (P0_real p q)^[n] f b := by
  have h := P0_real_iter_mono hq hqp n hf b hb
  rwa [P0_real_iter_const hq hqp 0 n hb] at h

lemma P0_real_iter_indQ_at_inv_q {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2)
    (hcop : Nat.Coprime p q) :
    ∀ n : ℕ, (((D_pq p q : ℝ) * (q : ℝ)) / (p : ℝ)) ^ n ≤
      (P0_real p q)^[n] (indQ q) (1 / (q : ℝ))
  | 0 => by simp [indQ]
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
    have hppos : (0 : ℝ) < (p : ℝ) := cast_p_pos hq hqp
    have h1q : (1 / (q : ℝ)) ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)) := ⟨by positivity, le_rfl⟩
    have hms := mOf_spec (by omega : 1 ≤ p) h1q.1
    have h2b : (((p : ℝ) * (1 / (q : ℝ)) - (mOf p (1 / (q : ℝ)) : ℝ)) / (q : ℝ)) ∈
        Set.Ioc (0 : ℝ) (1 / (q : ℝ)) :=
      ⟨div_pos (by linarith [hms.1]) hqpos,
       (div_le_div_iff_of_pos_right hqpos).mpr (by linarith [hms.2])⟩
    have hterm2_nn : 0 ≤ (((p : ℝ) * (1 / (q : ℝ)) - (mOf p (1 / (q : ℝ)) : ℝ)) /
        ((p : ℝ) * (1 / (q : ℝ)))) * (P0_real p q)^[n] (indQ q) _ :=
      mul_nonneg (div_nonneg (by linarith [hms.1]) (by positivity))
        (P0_real_iter_nonneg hq hqp n (fun x _ => indQ_nonneg q x) h2b)
    unfold P0_real
    have hmD : mOf p (1 / (q : ℝ)) = D_pq p q := mOf_one_div_q hq hqp hpq2 hcop
    have hw : (mOf p (1 / (q : ℝ)) : ℝ) / ((p : ℝ) * (1 / (q : ℝ))) =
        ((D_pq p q : ℝ) * (q : ℝ)) / (p : ℝ) := by
      rw [hmD]; field_simp [ne_of_gt hqpos, ne_of_gt hppos]
    have hih := P0_real_iter_indQ_at_inv_q hq hqp hpq2 hcop n
    calc (((D_pq p q : ℝ) * (q : ℝ)) / (p : ℝ)) ^ (n + 1)
        = (((D_pq p q : ℝ) * (q : ℝ)) / (p : ℝ)) * (((D_pq p q : ℝ) * (q : ℝ)) / (p : ℝ)) ^ n :=
          pow_succ' _ n
      _ ≤ (((D_pq p q : ℝ) * (q : ℝ)) / (p : ℝ)) * (P0_real p q)^[n] (indQ q) (1 / (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hih (by positivity)
      _ ≤ ((mOf p (1 / (q : ℝ)) : ℝ) / ((p : ℝ) * (1 / (q : ℝ)))) *
            (P0_real p q)^[n] (indQ q) (1 / (q : ℝ)) +
          (((p : ℝ) * (1 / (q : ℝ)) - (mOf p (1 / (q : ℝ)) : ℝ)) / ((p : ℝ) * (1 / (q : ℝ)))) *
            (P0_real p q)^[n] (indQ q)
              (((p : ℝ) * (1 / (q : ℝ)) - (mOf p (1 / (q : ℝ)) : ℝ)) / (q : ℝ)) := by
          rw [hw]; linarith

/-- General pre-hitting probability lower bound for any `m ≥ 1` and `b ∈ ((1/p)(q/p)^(m-1), 1/q]`. -/
lemma pre_hitting_ge {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2)
    (hcop : Nat.Coprime p q) :
    ∀ (m : ℕ), 1 ≤ m → ∀ {b : ℝ}, b ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)) →
      (1 / (p : ℝ)) * ((q : ℝ) / (p : ℝ)) ^ (m - 1) < b →
      ((q : ℝ) / (p : ℝ)) * (((D_pq p q : ℝ) * (q : ℝ)) / (p : ℝ)) ^ (m - 1) ≤
        (P0_real p q)^[m] (indQ q) b := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _ b hb hblb
    have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
    have hppos : (0 : ℝ) < (p : ℝ) := cast_p_pos hq hqp
    have hDb := D_pq_bounds hq hqp hpq2 hcop
    by_cases hgt : 1 / (p : ℝ) < b
    · -- Jump directly to 1/q at step 1, then stay for m steps
      rw [Function.iterate_succ_apply']
      have hms := mOf_spec (by omega : 1 ≤ p) hb.1
      have hm_ge1 : 1 ≤ mOf p b := by
        by_contra h0
        have hm0 : mOf p b = 0 := by omega
        have hle := (mOf_eq_zero_iff (by omega) hb.1).mp hm0
        have : 1 < (p : ℝ) * b := (div_lt_iff₀' hppos).mp (by simpa [one_div] using hgt)
        linarith
      have hw_ge : (q : ℝ) / (p : ℝ) ≤ (mOf p b : ℝ) / ((p : ℝ) * b) := by
        have hm1 : (1 : ℝ) ≤ (mOf p b : ℝ) := by exact_mod_cast hm_ge1
        rw [div_le_div_iff₀ hppos (mul_pos hppos hb.1)]
        have : (q : ℝ) * b ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hb.2 hqpos.le
          rwa [mul_one_div_cancel (ne_of_gt hqpos)] at this
        nlinarith
      have h2b : (((p : ℝ) * b - (mOf p b : ℝ)) / (q : ℝ)) ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)) :=
        ⟨div_pos (by linarith [hms.1]) hqpos,
         (div_le_div_iff_of_pos_right hqpos).mpr (by linarith [hms.2])⟩
      have hterm2_nn : 0 ≤ (((p : ℝ) * b - (mOf p b : ℝ)) / ((p : ℝ) * b)) *
          (P0_real p q)^[m] (indQ q) (((p : ℝ) * b - (mOf p b : ℝ)) / (q : ℝ)) :=
        mul_nonneg (div_nonneg (by linarith [hms.1]) (mul_pos hppos hb.1).le)
          (P0_real_iter_nonneg hq hqp m (fun x _ => indQ_nonneg q x) h2b)
      have hret := P0_real_iter_indQ_at_inv_q hq hqp hpq2 hcop m
      have hret_nn : 0 ≤ (P0_real p q)^[m] (indQ q) (1 / (q : ℝ)) :=
        P0_real_iter_nonneg hq hqp m (fun x _ => indQ_nonneg q x) ⟨by positivity, le_rfl⟩
      unfold P0_real
      simp only [Nat.add_sub_cancel]
      calc ((q : ℝ) / (p : ℝ)) * (((D_pq p q : ℝ) * (q : ℝ)) / (p : ℝ)) ^ m
          ≤ ((q : ℝ) / (p : ℝ)) * (P0_real p q)^[m] (indQ q) (1 / (q : ℝ)) :=
            mul_le_mul_of_nonneg_left hret (by positivity)
        _ ≤ ((mOf p b : ℝ) / ((p : ℝ) * b)) * (P0_real p q)^[m] (indQ q) (1 / (q : ℝ)) :=
            mul_le_mul_of_nonneg_right hw_ge hret_nn
        _ ≤ ((mOf p b : ℝ) / ((p : ℝ) * b)) * (P0_real p q)^[m] (indQ q) (1 / (q : ℝ)) +
            (((p : ℝ) * b - (mOf p b : ℝ)) / ((p : ℝ) * b)) *
              (P0_real p q)^[m] (indQ q) (((p : ℝ) * b - (mOf p b : ℝ)) / (q : ℝ)) := by
            linarith
    · -- Deterministic step b ↦ (p/q) * b
      have hble : b ≤ 1 / (p : ℝ) := le_of_not_gt hgt
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        simp only [Nat.add_sub_cancel, pow_zero, mul_one] at hblb
        linarith
      have hpb_le1 : (p : ℝ) * b ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hble hppos.le
        rwa [mul_one_div_cancel (ne_of_gt hppos)] at this
      have hm0 : mOf p b = 0 := (mOf_eq_zero_iff (by omega) hb.1).mpr hpb_le1
      rw [Function.iterate_succ_apply', P0_real_of_mOf_zero (by omega) _ hb.1 hm0]
      have hnext_mem : ((p : ℝ) / (q : ℝ)) * b ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)) := by
        constructor
        · exact mul_pos (by positivity) hb.1
        · rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hqpos]
          exact hpb_le1
      have hnext_lb : (1 / (p : ℝ)) * ((q : ℝ) / (p : ℝ)) ^ (m - 1) < ((p : ℝ) / (q : ℝ)) * b := by
        have h1 : ((p : ℝ) / (q : ℝ)) * ((1 / (p : ℝ)) * ((q : ℝ) / (p : ℝ)) ^ m) <
            ((p : ℝ) / (q : ℝ)) * b := by
          simp only [Nat.add_sub_cancel] at hblb
          exact mul_lt_mul_of_pos_left hblb (by positivity)
        have h2 : ((p : ℝ) / (q : ℝ)) * ((1 / (p : ℝ)) * ((q : ℝ) / (p : ℝ)) ^ m) =
            (1 / (p : ℝ)) * ((q : ℝ) / (p : ℝ)) ^ (m - 1) := by
          have hm_eq : m = (m - 1) + 1 := by omega
          conv_lhs => rw [hm_eq, pow_succ']
          field_simp [ne_of_gt hqpos, ne_of_gt hppos]
        rwa [h2] at h1
      have hih := ih hm_pos hnext_mem hnext_lb
      have hDq_le1 : ((D_pq p q : ℝ) * (q : ℝ)) / (p : ℝ) ≤ 1 := by
        rw [div_le_one hppos]
        have : (q : ℝ) * (D_pq p q : ℝ) < (p : ℝ) := by exact_mod_cast hDb.2.2.1
        linarith
      have hpow_le : (((D_pq p q : ℝ) * (q : ℝ)) / (p : ℝ)) ^ m ≤
          (((D_pq p q : ℝ) * (q : ℝ)) / (p : ℝ)) ^ (m - 1) := by
        have hm_eq : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm_eq, pow_succ]
        exact mul_le_of_le_one_right (by positivity) hDq_le1
      simp only [Nat.add_sub_cancel]
      exact le_trans (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hih

/-- Universal parameter inequalities for `m_pre`, `u_*`, `c = (q/p)^m_tot`. -/
lemma universal_params_all_pq {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) (_hpq2 : p < q ^ 2)
    (hcop : Nat.Coprime p q) :
    4 * K_pq p q ≤ (p : ℝ) * ((p : ℝ) / (q : ℝ)) ^ (m_pre p q - 1) ∧
    ((q : ℝ) / (p : ℝ)) ^ (m_tot p q) ≤ 1 / 4 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have hppos : (0 : ℝ) < (p : ℝ) := cast_p_pos hq hqp
  have hpmq : (0 : ℝ) < (p : ℝ) - (q : ℝ) := by
    have : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
    linarith
  have hpq_gt1 : 1 < (p : ℝ) / (q : ℝ) := (one_lt_div hqpos).mpr (by exact_mod_cast hqp)
  have hlogpq_pos : 0 < Real.log ((p : ℝ) / (q : ℝ)) := Real.log_pos hpq_gt1
  have hceil_ge : 4 * (q : ℝ) / ((p : ℝ) - (q : ℝ)) ≤ ((p : ℝ) / (q : ℝ)) ^ (m_pre p q - 1) := by
    unfold m_pre
    simp only [Nat.add_sub_cancel]
    set x := Real.log (4 * (q : ℝ) / ((p : ℝ) - (q : ℝ))) / Real.log ((p : ℝ) / (q : ℝ))
    have hx_le : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
    have hmul : Real.log (4 * (q : ℝ) / ((p : ℝ) - (q : ℝ))) ≤
        (Nat.ceil x : ℝ) * Real.log ((p : ℝ) / (q : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hx_le hlogpq_pos.le
      rwa [div_mul_cancel₀ _ (ne_of_gt hlogpq_pos)] at h1
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log (by positivity), mul_comm, Real.exp_nat_mul, Real.exp_log (by positivity)] at hexp
    rw [mul_comm (q : ℝ) 4] at hexp
    exact hexp
  have hu_star : 4 * K_pq p q ≤ (p : ℝ) * ((p : ℝ) / (q : ℝ)) ^ (m_pre p q - 1) := by
    unfold K_pq
    have h1 := mul_le_mul_of_nonneg_left hceil_ge hppos.le
    calc 4 * ((p : ℝ) * (q : ℝ) / ((p : ℝ) - (q : ℝ)))
        = (p : ℝ) * (4 * (q : ℝ) / ((p : ℝ) - (q : ℝ))) := by ring
      _ ≤ (p : ℝ) * ((p : ℝ) / (q : ℝ)) ^ (m_pre p q - 1) := h1
  refine ⟨hu_star, ?_⟩
  by_cases hp5q : 5 * q < p
  · have hqp_le : (q : ℝ) / (p : ℝ) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ hppos (by norm_num)]
      have : (5 : ℝ) * (q : ℝ) < (p : ℝ) := by exact_mod_cast hp5q
      linarith
    have hmtot_ge2 : 2 ≤ m_tot p q := by
      unfold m_tot; have := m_pre_pos p q; have := d_core_pos p q; omega
    calc ((q : ℝ) / (p : ℝ)) ^ (m_tot p q)
        ≤ ((q : ℝ) / (p : ℝ)) ^ 2 :=
          pow_le_pow_of_le_one (by positivity) (by linarith) hmtot_ge2
      _ ≤ (1 / 5 : ℝ) ^ 2 := by gcongr
      _ ≤ 1 / 4 := by norm_num
  · by_cases hp2q : 2 * q ≤ p
    · have hp_lt_5q : p < 5 * q := by
        have hne : p ≠ 5 * q := by
          intro heq
          have hdvd : q ∣ p := ⟨5, by omega⟩
          have hg : q ∣ Nat.gcd p q := Nat.dvd_gcd hdvd (dvd_refl q)
          rw [hcop.gcd_eq_one] at hg
          have := Nat.le_of_dvd (by omega) hg
          omega
        omega
      have hgt1 : 1 < 4 * (q : ℝ) / ((p : ℝ) - (q : ℝ)) := by
        rw [one_lt_div hpmq]
        have : (p : ℝ) < 5 * (q : ℝ) := by exact_mod_cast hp_lt_5q
        linarith
      have hx_pos : 0 < Real.log (4 * (q : ℝ) / ((p : ℝ) - (q : ℝ))) / Real.log ((p : ℝ) / (q : ℝ)) :=
        div_pos (Real.log_pos hgt1) hlogpq_pos
      have hmpre_ge2 : 2 ≤ m_pre p q := by
        unfold m_pre
        have h1 : 1 ≤ Nat.ceil (Real.log (4 * (q : ℝ) / ((p : ℝ) - (q : ℝ))) /
            Real.log ((p : ℝ) / (q : ℝ))) := Nat.one_le_iff_ne_zero.mpr (by
          intro h0
          have := Nat.ceil_eq_zero.mp h0
          linarith)
        omega
      have hmtot_ge3 : 3 ≤ m_tot p q := by
        unfold m_tot; have := d_core_pos p q; omega
      have hqp_le : (q : ℝ) / (p : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hppos (by norm_num)]
        have : 2 * (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2q
        linarith
      calc ((q : ℝ) / (p : ℝ)) ^ (m_tot p q)
          ≤ ((q : ℝ) / (p : ℝ)) ^ 3 :=
            pow_le_pow_of_le_one (by positivity) (by linarith) hmtot_ge3
        _ ≤ (1 / 2 : ℝ) ^ 3 := by gcongr
        _ ≤ 1 / 4 := by norm_num
    · -- q < p < 2 * q: (p/q)^(m_pre - 1) ≥ 4*q/(p-q) > 4
      have h4_le : 4 ≤ ((p : ℝ) / (q : ℝ)) ^ (m_pre p q - 1) := by
        have hgt4 : 4 < 4 * (q : ℝ) / ((p : ℝ) - (q : ℝ)) := by
          rw [lt_div_iff₀ hpmq]
          have : (p : ℝ) < 2 * (q : ℝ) := by exact_mod_cast (by omega : p < 2 * q)
          linarith
        linarith
      have hinv_le : ((q : ℝ) / (p : ℝ)) ^ (m_pre p q - 1) ≤ 1 / 4 := by
        have hinv : ((q : ℝ) / (p : ℝ)) ^ (m_pre p q - 1) =
            (((p : ℝ) / (q : ℝ)) ^ (m_pre p q - 1))⁻¹ := by
          rw [← inv_pow, inv_div]
        rw [hinv, one_div]
        exact inv_anti₀ (by norm_num) h4_le
      have hle_exp : m_pre p q - 1 ≤ m_tot p q := by unfold m_tot; omega
      have hqp_le1 : (q : ℝ) / (p : ℝ) ≤ 1 := (div_le_one hppos).mpr (by exact_mod_cast le_of_lt hqp)
      exact le_trans (pow_le_pow_of_le_one (by positivity) hqp_le1 hle_exp) hinv_le

/-- Real Möbius endpoint-maximum lemma on `[u_lo, u_hi]`. -/
lemma mobius_endpoint_max_real {A B β u_lo u_hi u : ℝ}
    (hlo : u_lo ≤ u) (hhi : u ≤ u_hi)
    (hd_lo : 0 < 1 + β * u_lo) (hd_u : 0 < 1 + β * u) (hd_hi : 0 < 1 + β * u_hi) :
    (A + B * u) / (1 + β * u) ≤
      max ((A + B * u_lo) / (1 + β * u_lo)) ((A + B * u_hi) / (1 + β * u_hi)) := by
  rcases le_total (B - A * β) 0 with hdec | hinc
  · refine le_trans ?_ (le_max_left _ _)
    rw [div_le_div_iff₀ hd_u hd_lo]
    nlinarith
  · refine le_trans ?_ (le_max_right _ _)
    rw [div_le_div_iff₀ hd_u hd_hi]
    nlinarith

/-- Real Region 1 antitone lemma: for `K ≥ 0, c ≤ 1, β > 0, u_star ≥ 0, u ≥ u_star`,
`R1(u) ≤ R1(u_star)`. -/
lemma R1_antitone_real {K c β u_star u : ℝ}
    (hK : 0 ≤ K) (hc : c ≤ 1) (hβ : 0 < β) (hus : 0 ≤ u_star) (hu : u_star ≤ u) :
    (1 + β * (c * u + K * (1 - c))) / (1 + β * u) ≤
      (1 + β * (c * u_star + K * (1 - c))) / (1 + β * u_star) := by
  have hd_u : 0 < 1 + β * u := by nlinarith
  have hd_us : 0 < 1 + β * u_star := by nlinarith
  rw [div_le_div_iff₀ hd_u hd_us]
  have h1 : 0 ≤ β * (1 - c) * (1 + β * K) * (u - u_star) := by
    have : 0 ≤ 1 - c := by linarith
    have : 0 ≤ 1 + β * K := by nlinarith
    have : 0 ≤ u - u_star := by linarith
    positivity
  linarith

/-- Universal closed-form real contraction lemma (Regions 1 & 2, `1 - S / 16`). -/
lemma universal_contraction_real {K u_star qR c S β : ℝ}
    (hq_pos : 0 < qR) (hqK : qR ≤ K) (hu_star : 4 * K ≤ u_star)
    (hc0 : 0 ≤ c) (hc14 : c ≤ 1 / 4) (hS0 : 0 < S) (hS25 : S < 2 / 5)
    (hβ_def : β = S / (4 * K)) :
    (∀ u : ℝ, u_star ≤ u →
      (1 + K * β) * ((1 + β * (c * u + K * (1 - c))) / (1 + β * u)) ≤ 1 - S / 16) ∧
    (∀ u : ℝ, qR ≤ u → u ≤ u_star →
      (1 + K * β) * (((1 - S) + β * (c * u + K * (1 - c) - qR * S)) / (1 + β * u)) ≤ 1 - S / 16) := by
  have hK_pos : 0 < K := lt_of_lt_of_le hq_pos hqK
  have hβ_pos : 0 < β := by rw [hβ_def]; positivity
  have hKβ : K * β = S / 4 := by
    rw [hβ_def]; field_simp [ne_of_gt hK_pos]
  have hKβ_lt : K * β < 1 / 10 := by linarith
  have hus_pos : 0 < u_star := by linarith
  have h1pKβ_pos : 0 < 1 + K * β := by linarith
  have ht_ge : S ≤ β * u_star := by nlinarith
  have hd_us : 0 < 1 + β * u_star := by nlinarith
  have hReg1_us : (1 + K * β) * ((1 + β * (c * u_star + K * (1 - c))) / (1 + β * u_star)) ≤
      1 - S / 16 := by
    rw [mul_div_assoc', div_le_iff₀ hd_us]
    set t := β * u_star
    set kb := K * β
    have hkb_le_t4 : 4 * kb ≤ t := by nlinarith
    have hnum_eq : (1 + kb) * (1 + β * (c * u_star + K * (1 - c))) =
        1 + (2 * kb + c * (t - kb)) + kb * (c * t + (1 - c) * kb) := by
      simp only [t, kb]; ring
    rw [hnum_eq]
    have hlin : 2 * kb + c * (t - kb) ≤ (11 / 16) * t := by nlinarith
    have hquad : kb * (c * t + (1 - c) * kb) ≤ (1 / 20) * t := by
      have h1 : c * t ≤ (1 / 4) * t := by nlinarith
      have h2 : (1 - c) * kb ≤ kb := by nlinarith
      have hsum : c * t + (1 - c) * kb ≤ (1 / 2) * t := by linarith
      nlinarith
    nlinarith
  have hReg1 : ∀ u : ℝ, u_star ≤ u →
      (1 + K * β) * ((1 + β * (c * u + K * (1 - c))) / (1 + β * u)) ≤ 1 - S / 16 := by
    intro u hu
    have hmono := R1_antitone_real (K := K) (c := c) (β := β) (u_star := u_star) (u := u)
      hK_pos.le (by linarith) hβ_pos hus_pos.le hu
    exact le_trans (mul_le_mul_of_nonneg_left hmono h1pKβ_pos.le) hReg1_us
  have hReg2_us : (1 + K * β) *
      (((1 - S) + β * (c * u_star + K * (1 - c) - qR * S)) / (1 + β * u_star)) ≤ 1 - S / 16 := by
    have hle : ((1 - S) + β * (c * u_star + K * (1 - c) - qR * S)) / (1 + β * u_star) ≤
        (1 + β * (c * u_star + K * (1 - c))) / (1 + β * u_star) := by
      apply div_le_div_of_nonneg_right _ hd_us.le
      have : 0 ≤ β * qR * S := by positivity
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left hle h1pKβ_pos.le) hReg1_us
  have hReg2_q : (1 + K * β) *
      (((1 - S) + β * (c * qR + K * (1 - c) - qR * S)) / (1 + β * qR)) ≤ 1 - S / 16 := by
    have hd_q : 0 < 1 + β * qR := by nlinarith
    have hR2q : ((1 - S) + β * (c * qR + K * (1 - c) - qR * S)) / (1 + β * qR) ≤
        1 - S + S / 4 := by
      rw [div_le_iff₀ hd_q, ← hKβ]
      have h1mc : 0 ≤ 1 - c := by linarith
      have hpos1 : 0 ≤ K * β * β * qR := by positivity
      have hpos2 : 0 ≤ β * (c * K + (1 - c) * qR) := by
        exact mul_nonneg hβ_pos.le (add_nonneg (mul_nonneg hc0 hK_pos.le) (mul_nonneg h1mc hq_pos.le))
      linarith
    have hmul : (1 + K * β) *
        (((1 - S) + β * (c * qR + K * (1 - c) - qR * S)) / (1 + β * qR)) ≤
        (1 + S / 4) * (1 - S + S / 4) := by
      rw [hKβ]
      exact mul_le_mul_of_nonneg_left hR2q (by linarith)
    nlinarith
  have hReg2 : ∀ u : ℝ, qR ≤ u → u ≤ u_star →
      (1 + K * β) * (((1 - S) + β * (c * u + K * (1 - c) - qR * S)) / (1 + β * u)) ≤ 1 - S / 16 := by
    intro u hqu huus
    have hd_lo : 0 < 1 + β * qR := by nlinarith
    have hd_u : 0 < 1 + β * u := by nlinarith
    have hmob := mobius_endpoint_max_real
      (A := (1 - S) + β * (K * (1 - c) - qR * S)) (B := β * c) (β := β)
      hqu huus hd_lo hd_u hd_us
    have hrew : ∀ x : ℝ,
        ((1 - S) + β * (c * x + K * (1 - c) - qR * S)) / (1 + β * x) =
          (((1 - S) + β * (K * (1 - c) - qR * S)) + (β * c) * x) / (1 + β * x) := by
      intro x; congr 1; ring
    rw [hrew u]
    refine le_trans (mul_le_mul_of_nonneg_left hmob h1pKβ_pos.le) ?_
    rw [mul_max_of_nonneg _ _ h1pKβ_pos.le]
    exact max_le (by rw [← hrew qR]; exact hReg2_q) (by rw [← hrew u_star]; exact hReg2_us)
  exact ⟨hReg1, hReg2⟩

/-- Core good-block bound from a core diamond + pre-hitting bound (used for BOTH Theorem 2 and Theorem 1!). -/
lemma good_block_from_core_and_pre {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p)
    {mPre dCore : ℕ} {κ pHit β u_star r0 : ℝ}
    (hκ_nn : 0 ≤ κ) (_hpHit_nn : 0 ≤ pHit) (hβ : 0 < β) (hus_pos : 0 < u_star)
    (hpre_hit : ∀ b ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)), 1 / u_star < b →
      pHit ≤ (P0_real p q)^[mPre] (indQ q) b)
    (hcore : ∀ (θcore : List ℝ) (f : ℝ → ℂ),
      θcore.length = dCore → deltaStar p q ≤ distInt (θcore.getD 0 0) →
      (∀ x ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)), ‖f x‖ ≤ W_fn β x) →
      ‖applyPChain p q θcore f (1 / (q : ℝ))‖ ≤
        (P0_real p q)^[dCore] (W_fn β) (1 / (q : ℝ)) - κ * W_fn β (1 / (q : ℝ)))
    (hR1 : ∀ u : ℝ, u_star ≤ u →
      (1 + K_pq p q * β) *
        ((1 + β * (((q : ℝ) / (p : ℝ)) ^ (mPre + dCore) * u +
          K_pq p q * (1 - ((q : ℝ) / (p : ℝ)) ^ (mPre + dCore)))) / (1 + β * u)) ≤ r0)
    (hR2 : ∀ u : ℝ, (q : ℝ) ≤ u → u ≤ u_star →
      (1 + K_pq p q * β) *
        (((1 - κ * pHit) + β * (((q : ℝ) / (p : ℝ)) ^ (mPre + dCore) * u +
          K_pq p q * (1 - ((q : ℝ) / (p : ℝ)) ^ (mPre + dCore)) - (q : ℝ) * (κ * pHit))) /
          (1 + β * u)) ≤ r0)
    (θpre θcore : List ℝ) (hpre_len : θpre.length = mPre) (hcore_len : θcore.length = dCore)
    (hθ : deltaStar p q ≤ distInt (θcore.getD 0 0))
    {M : ℝ} (hM : 0 ≤ M) {f : ℝ → ℂ}
    (hf : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)), ‖f x‖ ≤ M * W_fn β x) :
    ∀ b ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)),
      ‖applyPChain p q (θpre ++ θcore) f b‖ ≤ (r0 / (1 + K_pq p q * β)) * M * W_fn β b := by
  have h1pKβ_pos : 0 < 1 + K_pq p q * β := by
    have := K_pq_pos hq hqp; positivity
  rcases eq_or_lt_of_le hM with rfl | hMpos
  · intro b hb
    have h0 : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)), ‖f x‖ ≤ 0 := fun x hx => by
      simpa using hf x hx
    have hnorm := le_trans (norm_applyPChain_le hq hqp (θpre ++ θcore) f hb)
      (P0_real_iter_mono hq hqp _ h0 b hb)
    rw [P0_real_iter_const hq hqp 0 _ hb] at hnorm
    simpa using hnorm
  · -- Normalize g = (1 / M) • f so ‖g‖ ≤ W_fn β
    let f' : ℝ → ℂ := fun x => ((M⁻¹ : ℝ) : ℂ) * f x
    have hf' : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)), ‖f' x‖ ≤ W_fn β x := by
      intro x hx
      simp only [f', norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hM)]
      have := mul_le_mul_of_nonneg_left (hf x hx) (inv_nonneg.mpr hM)
      rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hMpos), one_mul] at this
    have hscale : ∀ (θs : List ℝ) (x : ℝ),
        applyPChain p q θs f x = ((M : ℝ) : ℂ) * applyPChain p q θs f' x := by
      intro θs
      induction θs with
      | nil =>
        intro x
        simp only [applyPChain, f', ← mul_assoc, ← Complex.ofReal_mul,
                   mul_inv_cancel₀ (ne_of_gt hMpos), Complex.ofReal_one, one_mul]
      | cons θ θs ih =>
        intro x
        simp only [applyPChain]
        unfold P_op
        rw [ih (1 / (q : ℝ)), ih (((p : ℝ) * x - (mOf p x : ℝ)) / (q : ℝ)),
            mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun d _ => by ring
        · ring
    -- Bound applyPChain θcore f' pointwise by P0^[dCore] W - κ * W(1/q) * indQ q
    have hcore_pt : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)),
        ‖applyPChain p q θcore f' x‖ ≤
          (P0_real p q)^[dCore] (W_fn β) x - (κ * W_fn β (1 / (q : ℝ))) * indQ q x := by
      intro x hx
      by_cases hx1q : x = 1 / (q : ℝ)
      · subst hx1q
        simp only [indQ, ↓reduceIte, mul_one]
        exact hcore θcore f' hcore_len hθ hf'
      · simp only [indQ, hx1q, ↓reduceIte, mul_zero, sub_zero]
        rw [← hcore_len]
        exact le_trans (norm_applyPChain_le hq hqp θcore f' hx)
          (P0_real_iter_mono hq hqp θcore.length hf' x hx)
    -- Apply P0^[mPre] to get bound for θpre ++ θcore on f'
    intro b hb
    rw [hscale (θpre ++ θcore) b, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM]
    have hstep1 : ‖applyPChain p q (θpre ++ θcore) f' b‖ ≤
        (P0_real p q)^[mPre + dCore] (W_fn β) b -
          (κ * W_fn β (1 / (q : ℝ))) * (P0_real p q)^[mPre] (indQ q) b := by
      rw [applyPChain_append]
      have h1 := norm_applyPChain_le hq hqp θpre (applyPChain p q θcore f') hb
      rw [hpre_len] at h1
      have h2 := P0_real_iter_mono hq hqp mPre hcore_pt b hb
      rw [P0_real_iter_sub, P0_real_iter_const_mul, ← Function.iterate_add_apply] at h2
      exact le_trans h1 h2
    -- Apply iterated Foster-Lyapunov to P0^[mPre + dCore] W b
    set c := ((q : ℝ) / (p : ℝ)) ^ (mPre + dCore)
    set u := phiR b
    have hW_b : W_fn β b = 1 + β * u := rfl
    have hW_1q : W_fn β (1 / (q : ℝ)) = 1 + β * (q : ℝ) := by
      unfold W_fn phiR; simp
    have hP0_W : (P0_real p q)^[mPre + dCore] (W_fn β) b ≤
        1 + β * (c * u + K_pq p q * (1 - c)) := by
      unfold W_fn
      rw [P0_real_iter_add, P0_real_iter_const hq hqp 1 _ hb, P0_real_iter_const_mul]
      have hfl := iterated_foster_lyapunov_real hq hqp (mPre + dCore) hb
      nlinarith
    have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
    have hu_ge_q : (q : ℝ) ≤ u := by
      unfold u phiR
      rw [le_div_iff₀ hb.1]
      have h1 := mul_le_mul_of_nonneg_left hb.2 hqpos.le
      rwa [mul_one_div_cancel (ne_of_gt hqpos)] at h1
    have hW_pos : 0 < W_fn β b := W_fn_pos hβ hb.1
    have hbound_f' : ‖applyPChain p q (θpre ++ θcore) f' b‖ ≤ (r0 / (1 + K_pq p q * β)) * W_fn β b := by
      rcases le_or_gt u_star u with hu_big | hu_small
      · -- Region 1: u ≥ u_star
        have hind_nn : 0 ≤ (P0_real p q)^[mPre] (indQ q) b :=
          P0_real_iter_nonneg hq hqp mPre (fun x _ => indQ_nonneg q x) hb
        have hW1q_pos : 0 < W_fn β (1 / (q : ℝ)) := W_fn_pos hβ (by positivity)
        have hsub_nn : 0 ≤ (κ * W_fn β (1 / (q : ℝ))) * (P0_real p q)^[mPre] (indQ q) b :=
          mul_nonneg (mul_nonneg hκ_nn hW1q_pos.le) hind_nn
        have hle_num : ‖applyPChain p q (θpre ++ θcore) f' b‖ ≤
            1 + β * (c * u + K_pq p q * (1 - c)) := by linarith
        have hR1u := hR1 u hu_big
        have hdiv : (1 + β * (c * u + K_pq p q * (1 - c))) / (1 + β * u) ≤
            r0 / (1 + K_pq p q * β) := by
          rw [le_div_iff₀' h1pKβ_pos]
          exact hR1u
        rw [hW_b]
        calc ‖applyPChain p q (θpre ++ θcore) f' b‖
            ≤ 1 + β * (c * u + K_pq p q * (1 - c)) := hle_num
          _ = ((1 + β * (c * u + K_pq p q * (1 - c))) / (1 + β * u)) * (1 + β * u) := by
              field_simp [ne_of_gt (by rwa [← hW_b] : 0 < 1 + β * u)]
          _ ≤ (r0 / (1 + K_pq p q * β)) * (1 + β * u) :=
              mul_le_mul_of_nonneg_right hdiv (by rwa [← hW_b] : 0 < 1 + β * u).le
      · -- Region 2: q ≤ u < u_star, so b > 1 / u_star
        have hb_gt : 1 / u_star < b := by
          have : 1 / b < u_star := hu_small
          rw [div_lt_iff₀ hus_pos]
          rw [div_lt_iff₀ hb.1] at this
          linarith
        have hhit := hpre_hit b hb hb_gt
        have hW1q_pos : 0 < W_fn β (1 / (q : ℝ)) := W_fn_pos hβ (by positivity)
        have hsub_ge : (κ * pHit) * (1 + β * (q : ℝ)) ≤
            (κ * W_fn β (1 / (q : ℝ))) * (P0_real p q)^[mPre] (indQ q) b := by
          rw [hW_1q]
          have h1p_nn : 0 ≤ 1 + β * (q : ℝ) := by positivity
          have := mul_le_mul_of_nonneg_left hhit (mul_nonneg hκ_nn h1p_nn)
          linarith
        have hle_num : ‖applyPChain p q (θpre ++ θcore) f' b‖ ≤
            (1 - κ * pHit) + β * (c * u + K_pq p q * (1 - c) - (q : ℝ) * (κ * pHit)) := by
          linarith
        have hR2u := hR2 u hu_ge_q hu_small.le
        have hdiv : ((1 - κ * pHit) + β * (c * u + K_pq p q * (1 - c) - (q : ℝ) * (κ * pHit))) /
            (1 + β * u) ≤ r0 / (1 + K_pq p q * β) := by
          rw [le_div_iff₀' h1pKβ_pos]
          exact hR2u
        rw [hW_b]
        calc ‖applyPChain p q (θpre ++ θcore) f' b‖
            ≤ (1 - κ * pHit) + β * (c * u + K_pq p q * (1 - c) - (q : ℝ) * (κ * pHit)) := hle_num
          _ = (((1 - κ * pHit) + β * (c * u + K_pq p q * (1 - c) - (q : ℝ) * (κ * pHit))) /
                (1 + β * u)) * (1 + β * u) := by
              field_simp [ne_of_gt (by rwa [← hW_b] : 0 < 1 + β * u)]
          _ ≤ (r0 / (1 + K_pq p q * β)) * (1 + β * u) :=
              mul_le_mul_of_nonneg_right hdiv (by rwa [← hW_b] : 0 < 1 + β * u).le
    calc M * ‖applyPChain p q (θpre ++ θcore) f' b‖
        ≤ M * ((r0 / (1 + K_pq p q * β)) * W_fn β b) := mul_le_mul_of_nonneg_left hbound_f' hM
      _ = (r0 / (1 + K_pq p q * β)) * M * W_fn β b := by ring

/-- Universal good-block contraction for ALL coprime `2 ≤ q < p < q^2`. -/
theorem good_block_contraction_all_pq {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2)
    (hcop : Nat.Coprime p q) (θpre θcore : List ℝ)
    (hpre_len : θpre.length = m_pre p q) (hcore_len : θcore.length = d_core p q)
    (hθ : deltaStar p q ≤ distInt (θcore.getD 0 0))
    {M : ℝ} (hM : 0 ≤ M) {f : ℝ → ℂ}
    (hf : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)), ‖f x‖ ≤ M * W_fn (S_pq p q / (4 * K_pq p q)) x) :
    ∀ b ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)),
      ‖applyPChain p q (θpre ++ θcore) f b‖ ≤
        (r0_pq p q / (1 + K_pq p q * (S_pq p q / (4 * K_pq p q)))) *
          M * W_fn (S_pq p q / (4 * K_pq p q)) b := by
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have hppos : (0 : ℝ) < (p : ℝ) := cast_p_pos hq hqp
  have hS := S_pq_bounds hq hqp hpq2 hcop
  have hκ := kappa_pq_bounds hq hqp hpq2 hcop
  have hK_pos := K_pq_pos hq hqp
  set β := S_pq p q / (4 * K_pq p q)
  have hβ_pos : 0 < β := div_pos hS.1 (mul_pos (by norm_num) hK_pos)
  set u_star := (p : ℝ) * ((p : ℝ) / (q : ℝ)) ^ (m_pre p q - 1)
  have hus_pos : 0 < u_star := by positivity
  have hpar := universal_params_all_pq hq hqp hpq2 hcop
  have hcontr := universal_contraction_real (K := K_pq p q) (u_star := u_star) (qR := (q : ℝ))
    (c := ((q : ℝ) / (p : ℝ)) ^ (m_tot p q)) (S := S_pq p q) (β := β)
    hqpos (q_le_K_pq hq hqp) hpar.1 (by positivity) hpar.2 hS.1 hS.2 rfl
  have hpHit_nn : 0 ≤ p_hit p q := by unfold p_hit; positivity
  refine good_block_from_core_and_pre hq hqp hκ.1.le hpHit_nn hβ_pos hus_pos ?_ ?_ hcontr.1 hcontr.2
    θpre θcore hpre_len hcore_len hθ hM hf
  · intro b hb hblb
    have h1u : 1 / u_star = (1 / (p : ℝ)) * ((q : ℝ) / (p : ℝ)) ^ (m_pre p q - 1) := by
      simp only [u_star]
      rw [div_pow, div_pow]
      field_simp [ne_of_gt hppos, ne_of_gt hqpos]
    rw [h1u] at hblb
    exact pre_hitting_ge hq hqp hpq2 hcop (m_pre p q) (m_pre_pos p q) hb hblb
  · intro θc g hlen hdist hg
    exact core_diamond_all_pq hq hqp hpq2 hcop θc hlen hdist g (W_fn β) hg

/-- **General Disjoint Good-Block Contraction Lemma**:
If `θs` contains `Q` pairwise disjoint length-`(mPre + dCore)` good blocks (at increasing core
indices `j_0 < j_1 < ... < j_{Q-1}` with `mPre ≤ j_0`, `j_i + (mPre + dCore) ≤ j_{i+1}`,
`j_{Q-1} + dCore ≤ θs.length`, and `distInt (θs[j_i]) ≥ δ_*`), and every single good block
satisfies the weighted contraction `≤ (r0 / (1 + K β))`, then
`‖applyPChain p q θs phiC (1/q)‖ ≤ ((1 + q β)(1 + K β) / β) * r0 ^ Q`. -/
theorem applyPChain_disjoint_good_blocks {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p)
    {mPre dCore : ℕ} (hdCore : 1 ≤ dCore) {β r0 : ℝ} (hβ : 0 < β) (hr0_nn : 0 ≤ r0)
    (hgood : ∀ (θpre θcore : List ℝ), θpre.length = mPre → θcore.length = dCore →
      deltaStar p q ≤ distInt (θcore.getD 0 0) →
      ∀ {M : ℝ}, 0 ≤ M → ∀ {f : ℝ → ℂ},
        (∀ x ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)), ‖f x‖ ≤ M * W_fn β x) →
        ∀ b ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)),
          ‖applyPChain p q (θpre ++ θcore) f b‖ ≤ (r0 / (1 + K_pq p q * β)) * M * W_fn β b) :
    ∀ (Q : ℕ) (θs : List ℝ) (js : Fin Q → ℕ),
      (∀ i : Fin Q, mPre ≤ js i ∧ js i + dCore ≤ θs.length) →
      (∀ i : Fin Q, deltaStar p q ≤ distInt (θs.getD (js i) 0)) →
      (∀ (i : ℕ) (hi : i + 1 < Q), js ⟨i, by omega⟩ + (mPre + dCore) ≤ js ⟨i + 1, hi⟩) →
      ∀ {M : ℝ}, 0 ≤ M → ∀ {f : ℝ → ℂ},
        (∀ x ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)), ‖f x‖ ≤ M * W_fn β x) →
        ∀ b ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)),
          ‖applyPChain p q θs f b‖ ≤ (1 + K_pq p q * β) * r0 ^ Q * M * W_fn β b := by
  intro Q
  induction Q with
  | zero =>
    intro θs _ _ _ _ M hM f hf b hb
    simpa using applyPChain_neutral_pointwise hq hqp hβ hM θs hf b hb
  | succ Q ih =>
    intro θs js hbounds hdist hsep M hM f hf b hb
    have h1pKβ_pos : 0 < 1 + K_pq p q * β := by
      have := K_pq_pos hq hqp; positivity
    let j0 : ℕ := js ⟨0, by omega⟩
    let s0 : ℕ := j0 - mPre
    let e0 : ℕ := j0 + dCore
    have hj0_b := hbounds ⟨0, by omega⟩
    have hs0_add : s0 + mPre = j0 := Nat.sub_add_cancel hj0_b.1
    have he0_le : e0 ≤ θs.length := hj0_b.2
    let neut0 : List ℝ := θs.take s0
    let pre0 : List ℝ := (θs.drop s0).take mPre
    let core0 : List ℝ := (θs.drop j0).take dCore
    let tail : List ℝ := θs.drop e0
    have hsplit : θs = neut0 ++ (pre0 ++ core0) ++ tail := by
      have h1 : θs = θs.take s0 ++ θs.drop s0 := (List.take_append_drop s0 θs).symm
      have h2 : θs.drop s0 = pre0 ++ θs.drop j0 := by
        calc θs.drop s0 = (θs.drop s0).take mPre ++ (θs.drop s0).drop mPre :=
              (List.take_append_drop mPre (θs.drop s0)).symm
          _ = pre0 ++ θs.drop j0 := by rw [List.drop_drop, hs0_add]
      have h3 : θs.drop j0 = core0 ++ tail := by
        calc θs.drop j0 = (θs.drop j0).take dCore ++ (θs.drop j0).drop dCore :=
              (List.take_append_drop dCore (θs.drop j0)).symm
          _ = core0 ++ tail := by rw [List.drop_drop]
      rw [h1, h2, h3]
      simp [neut0, List.append_assoc]
    have hpre0_len : pre0.length = mPre := by
      simp only [pre0, List.length_take, List.length_drop]
      omega
    have hcore0_len : core0.length = dCore := by
      simp only [core0, List.length_take, List.length_drop]
      omega
    have hcore0_get0 : core0.getD 0 0 = θs.getD j0 0 := by
      simp only [core0, List.getD_eq_getElem?_getD,
                 List.getElem?_take_of_lt (by omega : 0 < dCore),
                 List.getElem?_drop, Nat.add_zero]
    -- Apply IH to tail with shifted indices js'(i) = js(i+1) - e0
    let js' : Fin Q → ℕ := fun i => js ⟨(i : ℕ) + 1, by omega⟩ - e0
    have htail_len : tail.length = θs.length - e0 := List.length_drop
    have hjs_ge : ∀ i : Fin Q, e0 + mPre ≤ js ⟨(i : ℕ) + 1, by omega⟩ := by
      intro i
      -- Induct on i.val to show j0 + (mPre + dCore) ≤ js (i + 1)
      have hmono : ∀ t : ℕ, (ht : t < Q) → j0 + (mPre + dCore) ≤ js ⟨t + 1, by omega⟩ := by
        intro t
        induction t with
        | zero => intro _; exact hsep 0 (by omega)
        | succ t iht =>
          intro ht
          have h1 := iht (by omega)
          have h2 := hsep (t + 1) (by omega)
          omega
      have := hmono i.val i.isLt
      simp only [e0]; omega
    have htail_bounds : ∀ i : Fin Q, mPre ≤ js' i ∧ js' i + dCore ≤ tail.length := by
      intro i
      have hbi := hbounds ⟨(i : ℕ) + 1, by omega⟩
      have hge := hjs_ge i
      simp only [js', htail_len]
      omega
    have htail_dist : ∀ i : Fin Q, deltaStar p q ≤ distInt (tail.getD (js' i) 0) := by
      intro i
      have hge := hjs_ge i
      have hget : tail.getD (js' i) 0 = θs.getD (js ⟨(i : ℕ) + 1, by omega⟩) 0 := by
        simp only [tail, js', List.getD_eq_getElem?_getD, List.getElem?_drop]
        congr 2; omega
      rw [hget]
      exact hdist ⟨(i : ℕ) + 1, by omega⟩
    have htail_sep : ∀ (i : ℕ) (hi : i + 1 < Q),
        js' ⟨i, by omega⟩ + (mPre + dCore) ≤ js' ⟨i + 1, hi⟩ := by
      intro i hi
      have hge1 : e0 + mPre ≤ js ⟨i + 1, by omega⟩ := hjs_ge ⟨i, by omega⟩
      have hge2 : e0 + mPre ≤ js ⟨i + 1 + 1, by omega⟩ := hjs_ge ⟨i + 1, hi⟩
      have hs := hsep (i + 1) (by omega)
      dsimp only [js']
      omega
    have htail_bound : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)),
        ‖applyPChain p q tail f x‖ ≤ ((1 + K_pq p q * β) * r0 ^ Q * M) * W_fn β x :=
      ih tail js' htail_bounds htail_dist htail_sep hM hf
    have hM1_nn : 0 ≤ (1 + K_pq p q * β) * r0 ^ Q * M := by positivity
    have hgood_bound : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)),
        ‖applyPChain p q (pre0 ++ core0) (applyPChain p q tail f) x‖ ≤
          ((r0 / (1 + K_pq p q * β)) * ((1 + K_pq p q * β) * r0 ^ Q * M)) * W_fn β x :=
      hgood pre0 core0 hpre0_len hcore0_len (by rw [hcore0_get0]; exact hdist ⟨0, by omega⟩)
        hM1_nn htail_bound
    have hM2_eq : (r0 / (1 + K_pq p q * β)) * ((1 + K_pq p q * β) * r0 ^ Q * M) = r0 ^ (Q + 1) * M := by
      rw [pow_succ']
      field_simp [ne_of_gt h1pKβ_pos]
    have hgood_bound' : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)),
        ‖applyPChain p q (pre0 ++ core0) (applyPChain p q tail f) x‖ ≤
          (r0 ^ (Q + 1) * M) * W_fn β x := by
      simpa [hM2_eq] using hgood_bound
    rw [hsplit, applyPChain_append, applyPChain_append]
    have hfinal := applyPChain_neutral_pointwise hq hqp hβ (by positivity : 0 ≤ r0 ^ (Q + 1) * M)
      neut0 hgood_bound' b hb
    simpa [mul_assoc] using hfinal

/-- General Fourier decay `‖muHat p q k r‖ ≤ C_1 * r_0 ^ Q` from `Q` disjoint good blocks. -/
theorem muHat_le_of_disjoint_good_blocks {p q k : ℕ} (hq : 2 ≤ q) (hqp : q < p)
    (hcop : Nat.Coprime p q)
    {mPre dCore : ℕ} (hdCore : 1 ≤ dCore) {β r0 : ℝ} (hβ : 0 < β) (hr0_nn : 0 ≤ r0)
    (hgood : ∀ (θpre θcore : List ℝ), θpre.length = mPre → θcore.length = dCore →
      deltaStar p q ≤ distInt (θcore.getD 0 0) →
      ∀ {M : ℝ}, 0 ≤ M → ∀ {f : ℝ → ℂ},
        (∀ x ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)), ‖f x‖ ≤ M * W_fn β x) →
        ∀ b ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)),
          ‖applyPChain p q (θpre ++ θcore) f b‖ ≤ (r0 / (1 + K_pq p q * β)) * M * W_fn β b)
    (r : ZMod (q ^ k)) (Q : ℕ) (js : Fin Q → ℕ)
    (hbounds : ∀ i : Fin Q, mPre ≤ js i ∧ js i + dCore ≤ k)
    (hdist : ∀ i : Fin Q, deltaStar p q ≤ distInt (thetaSeq p q k r (js i)))
    (hsep : ∀ (i : ℕ) (hi : i + 1 < Q), js ⟨i, by omega⟩ + (mPre + dCore) ≤ js ⟨i + 1, hi⟩) :
    ‖muHat p q k r‖ ≤ (((1 + (q : ℝ) * β) * (1 + K_pq p q * β)) / ((q : ℝ) * β)) * r0 ^ Q := by
  have hphi_bound : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / (q : ℝ)), ‖phiC x‖ ≤ (1 / β) * W_fn β x := by
    intro x hx
    unfold phiC W_fn phiR
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
    have h1 : 1 / x ≤ (1 / β) * (1 + β * (1 / x)) := by
      have : (1 / β) * (1 + β * (1 / x)) = 1 / β + 1 / x := by
        field_simp [ne_of_gt hβ]
      rw [this]
      linarith [show 0 < 1 / β by positivity]
    exact h1
  have hlen : (thetaList p q k r).length = k := List.length_ofFn
  have hbounds' : ∀ i : Fin Q, mPre ≤ js i ∧ js i + dCore ≤ (thetaList p q k r).length := by
    simpa [hlen] using hbounds
  have hdist' : ∀ i : Fin Q, deltaStar p q ≤ distInt ((thetaList p q k r).getD (js i) 0) := by
    intro i
    have hlt : js i < k := by have := hbounds i; omega
    have hget : (thetaList p q k r).getD (js i) 0 = thetaSeq p q k r (js i) := by
      simp [thetaList, List.getD_eq_getElem?_getD, hlt]
    rw [hget]
    exact hdist i
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have hppos : (0 : ℝ) < (p : ℝ) := cast_p_pos hq hqp
  have hchain := applyPChain_disjoint_good_blocks hq hqp hdCore hβ hr0_nn hgood
    Q (thetaList p q k r) js hbounds' hdist' hsep (by positivity : 0 ≤ 1 / β) hphi_bound
    (1 / (q : ℝ)) ⟨by positivity, le_rfl⟩
  have hW1q : W_fn β (1 / (q : ℝ)) = 1 + (q : ℝ) * β := by
    unfold W_fn phiR; simp [mul_comm]
  rw [hW1q] at hchain
  have hcard_lb := (SigmaZ_card_bounds hq hqp hcop (k := k)).1
  have hcard_pos : (0 : ℝ) < ((SigmaZ p q k).card : ℝ) :=
    lt_of_lt_of_le (by positivity) hcard_lb
  unfold muHat
  rw [exact_fourier_identity hq hqp hcop r]
  simp only [norm_div, norm_mul, norm_one, norm_pow, Complex.norm_natCast]
  have hratio : ((p : ℝ) / (q : ℝ)) ^ k / ((SigmaZ p q k).card : ℝ) ≤ 1 :=
    (div_le_one hcard_pos).mpr hcard_lb
  calc (1 / (q : ℝ)) * ((p : ℝ) / (q : ℝ)) ^ k *
          ‖applyPChain p q (thetaList p q k r) phiC (1 / (q : ℝ))‖ / ((SigmaZ p q k).card : ℝ)
      = (((p : ℝ) / (q : ℝ)) ^ k / ((SigmaZ p q k).card : ℝ)) *
          ((1 / (q : ℝ)) * ‖applyPChain p q (thetaList p q k r) phiC (1 / (q : ℝ))‖) := by ring
    _ ≤ 1 * ((1 / (q : ℝ)) *
          ((1 + K_pq p q * β) * r0 ^ Q * (1 / β) * (1 + (q : ℝ) * β))) := by
        apply mul_le_mul hratio (mul_le_mul_of_nonneg_left hchain (by positivity))
          (by positivity) (by norm_num)
    _ = (((1 + (q : ℝ) * β) * (1 + K_pq p q * β)) / ((q : ℝ) * β)) * r0 ^ Q := by
        field_simp [ne_of_gt hqpos, ne_of_gt hβ]

/-- **Theorem 2 Good-Block Fourier Contraction** for ALL coprime `2 ≤ q < p < q^2`. -/
noncomputable def C1_pq (p q : ℕ) : ℝ :=
  let β := S_pq p q / (4 * K_pq p q)
  ((1 + (q : ℝ) * β) * (1 + K_pq p q * β)) / ((q : ℝ) * β)

lemma C1_pq_gt_one {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2)
    (hcop : Nat.Coprime p q) : 1 < C1_pq p q := by
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have hS := S_pq_bounds hq hqp hpq2 hcop
  have hK := K_pq_pos hq hqp
  unfold C1_pq
  dsimp only
  set β := S_pq p q / (4 * K_pq p q)
  have hβ : 0 < β := div_pos hS.1 (mul_pos (by norm_num) hK)
  rw [one_lt_div (mul_pos hqpos hβ)]
  nlinarith [mul_pos hK hβ, mul_pos (mul_pos hqpos hβ) (mul_pos hK hβ)]

theorem muHat_le_of_good_blocks_all_pq {p q k : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2)
    (hcop : Nat.Coprime p q) (r : ZMod (q ^ k)) (Q : ℕ) (js : Fin Q → ℕ)
    (hbounds : ∀ i : Fin Q, m_pre p q ≤ js i ∧ js i + d_core p q ≤ k)
    (hdist : ∀ i : Fin Q, deltaStar p q ≤ distInt (thetaSeq p q k r (js i)))
    (hsep : ∀ (i : ℕ) (hi : i + 1 < Q), js ⟨i, by omega⟩ + m_tot p q ≤ js ⟨i + 1, hi⟩) :
    ‖muHat p q k r‖ ≤ C1_pq p q * (r0_pq p q) ^ Q := by
  have hS := S_pq_bounds hq hqp hpq2 hcop
  have hK := K_pq_pos hq hqp
  have hβ : 0 < S_pq p q / (4 * K_pq p q) := div_pos hS.1 (mul_pos (by norm_num) hK)
  have hr0_nn : 0 ≤ r0_pq p q := by unfold r0_pq; linarith [hS.2]
  exact muHat_le_of_disjoint_good_blocks hq hqp hcop (d_core_pos p q) hβ hr0_nn
    (fun θpre θcore h1 h2 h3 _ hM _ hf =>
      good_block_contraction_all_pq hq hqp hpq2 hcop θpre θcore h1 h2 h3 hM hf)
    r Q js hbounds hdist hsep

/-! ### Theorem 1 Specialization: Mahler `3/2` with `p_2`-Skipping Certificate -/

lemma s_pq_32 : s_pq 3 2 = 1 := by
  have hlt := s_pq_spec (p := 3) (q := 2) (by omega) (by omega)
  have hmin0 : ¬ (2 ^ (0 + 2) < 3 ^ (0 + 1) * (3 - 2)) := by omega
  have hne0 : s_pq 3 2 ≠ 0 := by intro h0; rw [h0] at hlt; exact hmin0 hlt
  have hle1 : s_pq 3 2 ≤ 1 := by
    by_contra hgt
    have h1 := s_pq_min (p := 3) (q := 2) (by omega) (by omega) (j := 1) (by omega)
    omega
  omega

lemma d_core_32 : d_core 3 2 = 3 := by
  unfold d_core; simp [s_pq_32]

/-- Exact Mahler `3/2` core constant certificate via `Real.cos_pi_div_five` and pure-core `800000000000 < 894441^2`. -/
theorem mahler32_kappa0_lt :
    (11317 : ℝ) / 100000 < (16 / 27) * (1 - Real.cos (Real.pi / 5)) := by
  rw [Real.cos_pi_div_five]
  have hcert : (800000000000 : ℝ) < (894441 : ℝ) ^ 2 := by
    exact_mod_cast AdelicTransfer.PaperI.sqrt5_kappa0_int_cert
  have hsqrt5 : Real.sqrt 5 < 894441 / 400000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  linarith

lemma kappa_pq_32_eq : kappa_pq 3 2 = (16 / 27 : ℝ) * (1 - Real.cos (Real.pi / 5)) := by
  unfold kappa_pq deltaStar
  simp only [show 3 < 2 * 2 by omega, ↓reduceIte, d_core_32]
  have h1 : (2 : ℝ) * (((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) ^ 3 = 16 / 27 := by norm_num
  have h2 : Real.pi * (1 / (((3 : ℕ) : ℝ) + ((2 : ℕ) : ℝ))) = Real.pi / 5 := by norm_num; ring
  rw [h1, h2]

lemma mahler32_kappa0_lt_kappa : (11317 : ℝ) / 100000 < kappa_pq 3 2 := by
  rw [kappa_pq_32_eq]
  exact mahler32_kappa0_lt

/-- Exact bridge between `(P0_real 3 2)^[n] f (1/2)` and the pure-core renewal distribution
`AdelicTransfer.PaperI.mahler32_P0_dist n j`. -/
lemma orbitState_toReal (j : ℕ) :
    qratToReal (AdelicTransfer.PaperI.orbitState j) =
      (AdelicTransfer.PaperI.orbitNum j : ℝ) / ((2 : ℝ) ^ (j + 1)) := by
  unfold qratToReal AdelicTransfer.PaperI.orbitState AdelicTransfer.QRat.mk'
  push_cast
  rfl

lemma orbitState_mem_Ioc (j : ℕ) :
    qratToReal (AdelicTransfer.PaperI.orbitState j) ∈ Set.Ioc (0 : ℝ) (1 / (2 : ℝ)) := by
  rw [orbitState_toReal]
  have hpos : (0 : ℝ) < (AdelicTransfer.PaperI.orbitNum j : ℝ) :=
    Nat.cast_pos.mpr (AdelicTransfer.PaperI.orbitNum_pos j)
  have hle : (AdelicTransfer.PaperI.orbitNum j : ℝ) ≤ (2 : ℝ) ^ j := by
    exact_mod_cast AdelicTransfer.PaperI.orbitNum_le j
  constructor
  · positivity
  · rw [div_le_div_iff₀ (by positivity) (by norm_num), pow_succ']
    linarith

lemma mahler32_orbit_step_P0 (j : ℕ) (f : ℝ → ℝ) :
    P0_real 3 2 f (qratToReal (AdelicTransfer.PaperI.orbitState j)) =
      (if AdelicTransfer.PaperI.orbitState j ≤ 1 / 3 then 0
       else qratToReal ((1 / 3 : AdelicTransfer.QRat) / AdelicTransfer.PaperI.orbitState j)) *
        f (1 / 2) +
      (if AdelicTransfer.PaperI.orbitState j ≤ 1 / 3 then 1
       else qratToReal (1 - (1 / 3 : AdelicTransfer.QRat) / AdelicTransfer.PaperI.orbitState j)) *
        f (qratToReal (AdelicTransfer.PaperI.orbitState (j + 1))) := by
  have hmem := orbitState_mem_Ioc j
  have hst := orbitState_toReal j
  have hst1 := orbitState_toReal (j + 1)
  have h13 : qratToReal ((1 : AdelicTransfer.QRat) / 3) = (1 / 3 : ℝ) := by
    rw [qratToReal_div, qratToReal_one, qratToReal_lit]; norm_num
  by_cases hle : AdelicTransfer.PaperI.orbitState j ≤ 1 / 3
  · simp only [hle, ↓reduceIte, zero_mul, zero_add, one_mul]
    have hnat : 3 * AdelicTransfer.PaperI.orbitNum j ≤ 2 ^ (j + 1) :=
      (AdelicTransfer.PaperI.orbitState_le_one_third_iff j).mp hle
    have h3b : (3 : ℝ) * qratToReal (AdelicTransfer.PaperI.orbitState j) ≤ 1 := by
      have h1 := qratToReal_le hle
      rw [h13] at h1; linarith
    have hm0 : mOf 3 (qratToReal (AdelicTransfer.PaperI.orbitState j)) = 0 :=
      (mOf_eq_zero_iff (by omega) hmem.1).mpr (by simpa using h3b)
    rw [P0_real_of_mOf_zero (by omega) f hmem.1 hm0]
    congr 1
    have hstep := qratToReal_eqv (AdelicTransfer.PaperI.orbitState_step_le hnat)
    rw [qratToReal_mul, qratToReal_div, qratToReal_lit, qratToReal_lit] at hstep
    simpa using hstep
  · simp only [hle, ↓reduceIte]
    have hnat : ¬ (3 * AdelicTransfer.PaperI.orbitNum j ≤ 2 ^ (j + 1)) :=
      fun h => hle ((AdelicTransfer.PaperI.orbitState_le_one_third_iff j).mpr h)
    have hgt1 : 1 < (3 : ℝ) * qratToReal (AdelicTransfer.PaperI.orbitState j) := by
      rw [hst, mul_div_assoc', one_lt_div (by positivity)]
      have : 2 ^ (j + 1) < 3 * AdelicTransfer.PaperI.orbitNum j := by omega
      exact_mod_cast this
    have hle2 : (3 : ℝ) * qratToReal (AdelicTransfer.PaperI.orbitState j) ≤ 2 := by
      linarith [hmem.2]
    have hm1 : mOf 3 (qratToReal (AdelicTransfer.PaperI.orbitState j)) = 1 := by
      have hms := mOf_spec (by omega : 1 ≤ 3) hmem.1
      simp only [Nat.cast_ofNat] at hms
      have h1 : (1 : ℝ) < (mOf 3 (qratToReal (AdelicTransfer.PaperI.orbitState j)) : ℝ) + 1 :=
        lt_of_lt_of_le hgt1 hms.2
      have h2 : (mOf 3 (qratToReal (AdelicTransfer.PaperI.orbitState j)) : ℝ) < 2 :=
        lt_of_lt_of_le hms.1 hle2
      have h1' : 1 < mOf 3 (qratToReal (AdelicTransfer.PaperI.orbitState j)) + 1 := by exact_mod_cast h1
      have h2' : mOf 3 (qratToReal (AdelicTransfer.PaperI.orbitState j)) < 2 := by exact_mod_cast h2
      omega
    have hnext_b : ((3 : ℝ) * qratToReal (AdelicTransfer.PaperI.orbitState j) - 1) / 2 =
        qratToReal (AdelicTransfer.PaperI.orbitState (j + 1)) := by
      rw [hst, hst1]
      have hnum : AdelicTransfer.PaperI.orbitNum (j + 1) =
          3 * AdelicTransfer.PaperI.orbitNum j - 2 ^ (j + 1) := by
        conv => lhs; unfold AdelicTransfer.PaperI.orbitNum
        simp [hnat]
      rw [hnum, Nat.cast_sub (by omega)]
      push_cast
      field_simp [show (2 : ℝ) ^ (j + 1) ≠ 0 by positivity]
      ring
    unfold P0_real
    rw [hm1]
    simp only [Nat.cast_one, Nat.cast_ofNat, hnext_b]
    rw [qratToReal_sub, qratToReal_one, qratToReal_div, h13]
    have hbne : qratToReal (AdelicTransfer.PaperI.orbitState j) ≠ 0 := ne_of_gt hmem.1
    congr 1
    · congr 1; field_simp [hbne]
    · congr 1; field_simp [hbne]

lemma sumJumpRow_toReal (row : ℕ → AdelicTransfer.QRat) :
    ∀ k : ℕ, qratToReal (AdelicTransfer.PaperI.sumJumpRow row k) =
      ∑ j ∈ Finset.range k,
        qratToReal (row j) *
          (if AdelicTransfer.PaperI.orbitState j ≤ 1 / 3 then 0
           else qratToReal ((1 / 3 : AdelicTransfer.QRat) / AdelicTransfer.PaperI.orbitState j))
  | 0 => by simp [AdelicTransfer.PaperI.sumJumpRow, qratToReal_zero]
  | k + 1 => by
    simp only [AdelicTransfer.PaperI.sumJumpRow, Finset.sum_range_succ, qratToReal_add]
    rw [sumJumpRow_toReal row k]
    congr 1
    split_ifs
    · simp [qratToReal_zero]
    · rw [qratToReal_mul]

/-- Exact identity `(P0_real 3 2)^[n] f (1/2) = ∑_{j ≤ n} dist(n, j) * f(orbitState j)`. -/
theorem mahler32_P0_iter_eq_sum (f : ℝ → ℝ) :
    ∀ n : ℕ, (P0_real 3 2)^[n] f (1 / 2) =
      ∑ j ∈ Finset.range (n + 1),
        qratToReal (AdelicTransfer.PaperI.mahler32_P0_dist n j) *
          f (qratToReal (AdelicTransfer.PaperI.orbitState j))
  | 0 => by
    have h0 : qratToReal (AdelicTransfer.PaperI.orbitState 0) = 1 / 2 := by
      rw [orbitState_toReal]; norm_num [AdelicTransfer.PaperI.orbitNum]
    simp [AdelicTransfer.PaperI.mahler32_P0_dist, qratToReal_one, h0]
  | n + 1 => by
    rw [Function.iterate_succ_apply, mahler32_P0_iter_eq_sum (P0_real 3 2 f) n]
    have h0 : qratToReal (AdelicTransfer.PaperI.orbitState 0) = 1 / 2 := by
      rw [orbitState_toReal]; norm_num [AdelicTransfer.PaperI.orbitNum]
    have hstep : ∀ j ∈ Finset.range (n + 1),
        qratToReal (AdelicTransfer.PaperI.mahler32_P0_dist n j) *
          P0_real 3 2 f (qratToReal (AdelicTransfer.PaperI.orbitState j)) =
        (qratToReal (AdelicTransfer.PaperI.mahler32_P0_dist n j) *
          (if AdelicTransfer.PaperI.orbitState j ≤ 1 / 3 then 0
           else qratToReal ((1 / 3 : AdelicTransfer.QRat) / AdelicTransfer.PaperI.orbitState j))) *
          f (1 / 2) +
        qratToReal (AdelicTransfer.PaperI.mahler32_P0_dist (n + 1) (j + 1)) *
          f (qratToReal (AdelicTransfer.PaperI.orbitState (j + 1))) := by
      intro j _
      rw [mahler32_orbit_step_P0 j f, mul_add]
      congr 1
      · ring
      · simp only [AdelicTransfer.PaperI.mahler32_P0_dist]
        split_ifs
        · ring
        · rw [qratToReal_mul]; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← sumJumpRow_toReal (AdelicTransfer.PaperI.mahler32_P0_dist n) (n + 1)]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [AdelicTransfer.PaperI.mahler32_P0_dist, h0]
    ring

lemma mahler32_P0_dist_nonneg :
    ∀ n j : ℕ, 0 ≤ qratToReal (AdelicTransfer.PaperI.mahler32_P0_dist n j)
  | 0, 0 => by simp [AdelicTransfer.PaperI.mahler32_P0_dist, qratToReal_one]
  | 0, _ + 1 => by simp [AdelicTransfer.PaperI.mahler32_P0_dist, qratToReal_zero]
  | n + 1, 0 => by
    simp only [AdelicTransfer.PaperI.mahler32_P0_dist]
    rw [sumJumpRow_toReal]
    refine Finset.sum_nonneg fun j _ => mul_nonneg (mahler32_P0_dist_nonneg n j) ?_
    split_ifs
    · exact le_rfl
    · rw [qratToReal_div, qratToReal_div, qratToReal_one, qratToReal_lit]
      exact div_nonneg (by norm_num) (orbitState_mem_Ioc j).1.le
  | n + 1, j + 1 => by
    simp only [AdelicTransfer.PaperI.mahler32_P0_dist]
    split_ifs with hle
    · exact mahler32_P0_dist_nonneg n j
    · rw [qratToReal_mul, qratToReal_sub, qratToReal_one, qratToReal_div,
          qratToReal_div, qratToReal_one, qratToReal_lit]
      refine mul_nonneg (mahler32_P0_dist_nonneg n j) ?_
      have h13 : qratToReal ((1 : AdelicTransfer.QRat) / 3) = (1 / 3 : ℝ) := by
        rw [qratToReal_div, qratToReal_one, qratToReal_lit]; norm_num
      have hgt : 1 / 3 < qratToReal (AdelicTransfer.PaperI.orbitState j) := by
        by_contra h
        have h' : qratToReal (AdelicTransfer.PaperI.orbitState j) ≤ 1 / 3 := not_lt.mp h
        apply hle
        rw [← h13] at h'
        have hlt : AdelicTransfer.PaperI.orbitState j ≤ 1 / 3 := by
          unfold qratToReal at h'
          have hd1 := qratToReal_den_pos (AdelicTransfer.PaperI.orbitState j)
          have hd2 := qratToReal_den_pos ((1 : AdelicTransfer.QRat) / 3)
          rw [div_le_div_iff₀ hd1 hd2] at h'
          have hint : (AdelicTransfer.PaperI.orbitState j).num * (((1 : AdelicTransfer.QRat) / 3).den : ℤ) ≤
              ((1 : AdelicTransfer.QRat) / 3).num * ((AdelicTransfer.PaperI.orbitState j).den : ℤ) := by
            exact_mod_cast h'
          exact hint
        exact hlt
      have hdiv_le : (1 / 3 : ℝ) / qratToReal (AdelicTransfer.PaperI.orbitState j) ≤ 1 :=
        (div_le_one (orbitState_mem_Ioc j).1).mpr hgt.le
      linarith

/-- Exact return probability lower bound `(P0_real 3 2)^[n] (indQ 2) (1/2) ≥ 3328 / 6561`
for all `3 ≤ n ≤ 17`, directly imported from `AdelicTransfer.PaperI.mahler32_p2_skip_certificate`. -/
lemma mahler32_return_prob_ge_real {n : ℕ} (hlo : 3 ≤ n) (hhi : n ≤ 17) :
    (3328 : ℝ) / 6561 ≤ (P0_real 3 2)^[n] (indQ 2) (1 / 2) := by
  rw [mahler32_P0_iter_eq_sum]
  have h0 : qratToReal (AdelicTransfer.PaperI.orbitState 0) = 1 / 2 := by
    rw [orbitState_toReal]; norm_num [AdelicTransfer.PaperI.orbitNum]
  have hge0 : qratToReal (AdelicTransfer.PaperI.mahler32_P0_dist n 0) * indQ 2 (1 / 2) ≤
      ∑ j ∈ Finset.range (n + 1),
        qratToReal (AdelicTransfer.PaperI.mahler32_P0_dist n j) *
          indQ 2 (qratToReal (AdelicTransfer.PaperI.orbitState j)) := by
    rw [← h0]
    exact Finset.single_le_sum (f := fun j =>
      qratToReal (AdelicTransfer.PaperI.mahler32_P0_dist n j) *
        indQ 2 (qratToReal (AdelicTransfer.PaperI.orbitState j)))
      (fun j _ => mul_nonneg (mahler32_P0_dist_nonneg n j) (indQ_nonneg 2 _))
      (Finset.mem_range.mpr (by omega))
  have hind : indQ 2 (1 / 2) = 1 := by simp [indQ]
  rw [hind, mul_one] at hge0
  have hcert := qratToReal_le (AdelicTransfer.PaperI.mahler32_p2_skip_certificate.1 n hlo hhi)
  rw [qratToReal_div, qratToReal_lit, qratToReal_lit] at hcert
  norm_num at hcert
  exact le_trans hcert hge0

/-- `p_2`-skipping pre-hitting bound for Mahler `3/2`: every `b ∈ ((1/3)(2/3)^14, 1/2]`
hits `1/2` at step `18` with probability at least `6656 / 19683`. -/
lemma mahler32_pre_hit_aux :
    ∀ (k m : ℕ), k < m → ∀ {b : ℝ}, b ∈ Set.Ioc (0 : ℝ) (1 / 2) →
      (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ k < b →
      ∃ n : ℕ, m - 1 - k ≤ n ∧ n ≤ m - 1 ∧
        (2 / 3 : ℝ) * (P0_real 3 2)^[n] (indQ 2) (1 / 2) ≤ (P0_real 3 2)^[m] (indQ 2) b := by
  intro k
  induction k with
  | zero =>
    intro m hm b hb hblb
    simp only [pow_zero, mul_one, Nat.sub_zero] at hblb ⊢
    refine ⟨m - 1, le_rfl, le_rfl, ?_⟩
    have hm_eq : m = (m - 1) + 1 := by omega
    conv_rhs => rw [hm_eq, Function.iterate_succ_apply', P0_real_apply]
    have hms := mOf_spec (by omega : 1 ≤ 3) hb.1
    simp only [Nat.cast_ofNat] at hms
    have hm_ge1 : 1 ≤ mOf 3 b := by
      by_contra h0
      have hm0 : mOf 3 b = 0 := by omega
      have hle := (mOf_eq_zero_iff (by omega) hb.1).mp hm0
      simp only [Nat.cast_ofNat] at hle
      linarith
    have hw : (2 / 3 : ℝ) ≤ (mOf 3 b : ℝ) / ((3 : ℝ) * b) := by
      have hm1 : (1 : ℝ) ≤ (mOf 3 b : ℝ) := by exact_mod_cast hm_ge1
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith [hb.2]
    have h2b : (((3 : ℝ) * b - (mOf 3 b : ℝ)) / 2) ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
      ⟨div_pos (by linarith [hms.1]) (by norm_num),
       (div_le_div_iff_of_pos_right (by norm_num)).mpr (by linarith [hms.2])⟩
    have ht2_nn : 0 ≤ (((3 : ℝ) * b - (mOf 3 b : ℝ)) / ((3 : ℝ) * b)) *
        (P0_real 3 2)^[m - 1] (indQ 2) (((3 : ℝ) * b - (mOf 3 b : ℝ)) / 2) :=
      mul_nonneg (div_nonneg (by linarith [hms.1]) (by positivity))
        (P0_real_iter_nonneg (by omega) (by omega) (m - 1) (fun x _ => indQ_nonneg 2 x) h2b)
    have hret_nn : 0 ≤ (P0_real 3 2)^[m - 1] (indQ 2) (1 / 2) :=
      P0_real_iter_nonneg (by omega) (by omega) (m - 1) (fun x _ => indQ_nonneg 2 x)
        ⟨by norm_num, le_rfl⟩
    simp only [Nat.cast_ofNat]
    have h1 := mul_le_mul_of_nonneg_right hw hret_nn
    linarith
  | succ k ih =>
    intro m hm b hb hblb
    by_cases hgt : (1 / 3 : ℝ) < b
    · refine ⟨m - 1, by omega, le_rfl, ?_⟩
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_rhs => rw [hm_eq, Function.iterate_succ_apply', P0_real_apply]
      have hms := mOf_spec (by omega : 1 ≤ 3) hb.1
      simp only [Nat.cast_ofNat] at hms
      have hm_ge1 : 1 ≤ mOf 3 b := by
        by_contra h0
        have hm0 : mOf 3 b = 0 := by omega
        have hle := (mOf_eq_zero_iff (by omega) hb.1).mp hm0
        simp only [Nat.cast_ofNat] at hle
        linarith
      have hw : (2 / 3 : ℝ) ≤ (mOf 3 b : ℝ) / ((3 : ℝ) * b) := by
        have hm1 : (1 : ℝ) ≤ (mOf 3 b : ℝ) := by exact_mod_cast hm_ge1
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith [hb.2]
      have h2b : (((3 : ℝ) * b - (mOf 3 b : ℝ)) / 2) ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
        ⟨div_pos (by linarith [hms.1]) (by norm_num),
         (div_le_div_iff_of_pos_right (by norm_num)).mpr (by linarith [hms.2])⟩
      have ht2_nn : 0 ≤ (((3 : ℝ) * b - (mOf 3 b : ℝ)) / ((3 : ℝ) * b)) *
          (P0_real 3 2)^[m - 1] (indQ 2) (((3 : ℝ) * b - (mOf 3 b : ℝ)) / 2) :=
        mul_nonneg (div_nonneg (by linarith [hms.1]) (by positivity))
          (P0_real_iter_nonneg (by omega) (by omega) (m - 1) (fun x _ => indQ_nonneg 2 x) h2b)
      have hret_nn : 0 ≤ (P0_real 3 2)^[m - 1] (indQ 2) (1 / 2) :=
        P0_real_iter_nonneg (by omega) (by omega) (m - 1) (fun x _ => indQ_nonneg 2 x)
          ⟨by norm_num, le_rfl⟩
      simp only [Nat.cast_ofNat]
      have h1 := mul_le_mul_of_nonneg_right hw hret_nn
      linarith
    · have hble : b ≤ 1 / 3 := le_of_not_gt hgt
      have hm0 : mOf 3 b = 0 := (mOf_eq_zero_iff (by omega) hb.1).mpr (by norm_num; linarith)
      have hm_eq : m = (m - 1) + 1 := by omega
      have hnext_mem : ((3 : ℝ) / 2) * b ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
        ⟨mul_pos (by norm_num) hb.1, by linarith⟩
      have hnext_lb : (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ k < ((3 : ℝ) / 2) * b := by
        rw [pow_succ'] at hblb
        linarith
      obtain ⟨n, hnlo, hnhi, hnb⟩ := ih (m - 1) (by omega) hnext_mem hnext_lb
      refine ⟨n, by omega, by omega, ?_⟩
      rw [hm_eq, Function.iterate_succ_apply', P0_real_of_mOf_zero (by omega) _ hb.1 hm0]
      simpa using hnb

theorem mahler32_pre_hitting_p2_skip {b : ℝ} (hb : b ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hblb : 1 / (3 * (3 / 2 : ℝ) ^ 14) < b) :
    (6656 : ℝ) / 19683 ≤ (P0_real 3 2)^[18] (indQ 2) b := by
  have h1u : 1 / (3 * (3 / 2 : ℝ) ^ 14) = (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ 14 := by norm_num
  rw [h1u] at hblb
  obtain ⟨n, hnlo, hnhi, hnb⟩ := mahler32_pre_hit_aux 14 18 (by omega) hb hblb
  have hret := mahler32_return_prob_ge_real (n := n) (by omega) (by omega)
  linarith

/-- Exact `p_2`-skipping good-block contraction for Mahler `3/2`:
`m_pre = 18, d_core = 3, m_tot = 21, β = 1/20000, r_0 = 962219 / 1000000`. -/
theorem mahler32_good_block_contraction (θpre θcore : List ℝ)
    (hpre_len : θpre.length = 18) (hcore_len : θcore.length = 3)
    (hθ : deltaStar 3 2 ≤ distInt (θcore.getD 0 0))
    {M : ℝ} (hM : 0 ≤ M) {f : ℝ → ℂ}
    (hf : ∀ x ∈ Set.Ioc (0 : ℝ) (1 / (2 : ℝ)), ‖f x‖ ≤ M * W_fn (1 / 20000 : ℝ) x) :
    ∀ b ∈ Set.Ioc (0 : ℝ) (1 / (2 : ℝ)),
      ‖applyPChain 3 2 (θpre ++ θcore) f b‖ ≤
        ((962219 / 1000000 : ℝ) / (1 + K_pq 3 2 * (1 / 20000 : ℝ))) *
          M * W_fn (1 / 20000 : ℝ) b := by
  have hK32 : K_pq 3 2 = 6 := by unfold K_pq; norm_num
  set uStar : ℝ := 3 * (3 / 2 : ℝ) ^ 14
  set β : ℝ := 1 / 20000
  set κ0 : ℝ := 11317 / 100000
  set pHit : ℝ := 6656 / 19683
  set c21 : ℝ := (2 / 3 : ℝ) ^ 21
  set S : ℝ := κ0 * pHit
  -- Lift the 3 exact kernel-checked endpoint bounds from AdelicTransfer.PaperI
  have hv1 : (1 + 6 * β) * ((1 + β * (c21 * uStar + 6 * (1 - c21))) / (1 + β * uStar)) ≤
      962219 / 1000000 := by
    have h := qratToReal_le AdelicTransfer.PaperI.m32_v1_bound
    unfold AdelicTransfer.PaperI.R1 AdelicTransfer.PaperI.m32_uStar
      AdelicTransfer.PaperI.m32_cM AdelicTransfer.PaperI.m32_beta at h
    simp only [qratToReal_add, qratToReal_sub, qratToReal_mul, qratToReal_div,
               qratToReal_pow] at h
    rw [qratToReal_lit 1, qratToReal_lit 2, qratToReal_lit 3, qratToReal_lit 6,
        qratToReal_lit 20000, qratToReal_lit 962219, qratToReal_lit 1000000] at h
    simpa only [uStar, β, c21, Nat.cast_one, Nat.cast_ofNat] using h
  have hv2a : (1 + 6 * β) * (((1 - S) + β * (c21 * 2 + 6 * (1 - c21) - 2 * S)) / (1 + β * 2)) ≤
      962219 / 1000000 := by
    have h := qratToReal_le AdelicTransfer.PaperI.m32_v2a_bound
    unfold AdelicTransfer.PaperI.R2 AdelicTransfer.PaperI.m32_S
      AdelicTransfer.PaperI.m32_kappa0 AdelicTransfer.PaperI.m32_pHit
      AdelicTransfer.PaperI.m32_cM AdelicTransfer.PaperI.m32_beta at h
    simp only [qratToReal_add, qratToReal_sub, qratToReal_mul, qratToReal_div,
               qratToReal_pow] at h
    rw [qratToReal_lit 1, qratToReal_lit 2, qratToReal_lit 3, qratToReal_lit 6,
        qratToReal_lit 11317, qratToReal_lit 100000, qratToReal_lit 6656,
        qratToReal_lit 19683, qratToReal_lit 20000, qratToReal_lit 962219,
        qratToReal_lit 1000000] at h
    simpa only [S, κ0, pHit, β, c21, Nat.cast_one, Nat.cast_ofNat] using h
  have hv2b : (1 + 6 * β) * (((1 - S) + β * (c21 * uStar + 6 * (1 - c21) - 2 * S)) / (1 + β * uStar)) ≤
      962219 / 1000000 := by
    have h := qratToReal_le AdelicTransfer.PaperI.m32_v2b_bound
    unfold AdelicTransfer.PaperI.R2 AdelicTransfer.PaperI.m32_S
      AdelicTransfer.PaperI.m32_kappa0 AdelicTransfer.PaperI.m32_pHit
      AdelicTransfer.PaperI.m32_uStar AdelicTransfer.PaperI.m32_cM
      AdelicTransfer.PaperI.m32_beta at h
    simp only [qratToReal_add, qratToReal_sub, qratToReal_mul, qratToReal_div,
               qratToReal_pow] at h
    rw [qratToReal_lit 1, qratToReal_lit 2, qratToReal_lit 3, qratToReal_lit 6,
        qratToReal_lit 11317, qratToReal_lit 100000, qratToReal_lit 6656,
        qratToReal_lit 19683, qratToReal_lit 20000, qratToReal_lit 962219,
        qratToReal_lit 1000000] at h
    simpa only [S, κ0, pHit, uStar, β, c21, Nat.cast_one, Nat.cast_ofNat] using h
  have h1p6b_pos : 0 < 1 + 6 * β := by positivity
  have hβ_pos : 0 < β := by positivity
  have hR1 : ∀ u : ℝ, uStar ≤ u →
      (1 + K_pq 3 2 * β) *
        ((1 + β * (((2 : ℝ) / (3 : ℝ)) ^ (18 + 3) * u +
          K_pq 3 2 * (1 - ((2 : ℝ) / (3 : ℝ)) ^ (18 + 3)))) / (1 + β * u)) ≤ 962219 / 1000000 := by
    intro u hu
    rw [hK32]
    have hmono := R1_antitone_real (K := 6) (c := c21) (β := β) (u_star := uStar) (u := u)
      (by norm_num) (by norm_num [c21]) hβ_pos (by positivity) hu
    exact le_trans (mul_le_mul_of_nonneg_left hmono h1p6b_pos.le) hv1
  have hR2 : ∀ u : ℝ, (2 : ℝ) ≤ u → u ≤ uStar →
      (1 + K_pq 3 2 * β) *
        (((1 - κ0 * pHit) + β * (((2 : ℝ) / (3 : ℝ)) ^ (18 + 3) * u +
          K_pq 3 2 * (1 - ((2 : ℝ) / (3 : ℝ)) ^ (18 + 3)) - (2 : ℝ) * (κ0 * pHit))) /
          (1 + β * u)) ≤ 962219 / 1000000 := by
    intro u h2u huus
    rw [hK32]
    have hd_lo : 0 < 1 + β * 2 := by positivity
    have hd_u : 0 < 1 + β * u := by nlinarith
    have hd_hi : 0 < 1 + β * uStar := by positivity
    have hmob := mobius_endpoint_max_real
      (A := (1 - S) + β * (6 * (1 - c21) - 2 * S)) (B := β * c21) (β := β)
      h2u huus hd_lo hd_u hd_hi
    have hrew : ∀ x : ℝ,
        ((1 - S) + β * (c21 * x + 6 * (1 - c21) - 2 * S)) / (1 + β * x) =
          (((1 - S) + β * (6 * (1 - c21) - 2 * S)) + (β * c21) * x) / (1 + β * x) := by
      intro x; congr 1; ring
    change (1 + 6 * β) * (((1 - S) + β * (c21 * u + 6 * (1 - c21) - 2 * S)) / (1 + β * u)) ≤ _
    rw [hrew u]
    refine le_trans (mul_le_mul_of_nonneg_left hmob h1p6b_pos.le) ?_
    rw [mul_max_of_nonneg _ _ h1p6b_pos.le]
    exact max_le (by rw [← hrew 2]; exact hv2a) (by rw [← hrew uStar]; exact hv2b)
  refine good_block_from_core_and_pre (p := 3) (q := 2) (by omega) (by omega)
    (by positivity : 0 ≤ κ0) (by positivity : 0 ≤ pHit) hβ_pos
    (by positivity : 0 < uStar) ?_ ?_ hR1 hR2 θpre θcore hpre_len hcore_len hθ hM hf
  · intro b hb hblb
    exact mahler32_pre_hitting_p2_skip (by simpa using hb) hblb
  · intro θc g hlen hdist hg
    have hcore := core_diamond_all_pq (p := 3) (q := 2) (by omega) (by omega) (by omega)
      (by decide) θc (by rw [d_core_32]; exact hlen) hdist g (W_fn β) hg
    rw [d_core_32] at hcore
    simp only [Nat.cast_ofNat] at hcore ⊢
    have hWpos : 0 < W_fn β (1 / (2 : ℝ)) := W_fn_pos hβ_pos (by norm_num)
    have hκlt : κ0 < kappa_pq 3 2 := mahler32_kappa0_lt_kappa
    have hmul := mul_lt_mul_of_pos_right hκlt hWpos
    linarith

/-- **Theorem 1 Good-Block Fourier Contraction** for Mahler `3/2`:
`‖muHat 3 2 k r‖ ≤ 20013 * (962219 / 1000000) ^ Q`. -/
theorem muHat_le_of_good_blocks_mahler32 {k : ℕ} (r : ZMod (2 ^ k)) (Q : ℕ) (js : Fin Q → ℕ)
    (hbounds : ∀ i : Fin Q, 18 ≤ js i ∧ js i + 3 ≤ k)
    (hdist : ∀ i : Fin Q, deltaStar 3 2 ≤ distInt (thetaSeq 3 2 k r (js i)))
    (hsep : ∀ (i : ℕ) (hi : i + 1 < Q), js ⟨i, by omega⟩ + 21 ≤ js ⟨i + 1, hi⟩) :
    ‖muHat 3 2 k r‖ ≤ 20013 * (962219 / 1000000 : ℝ) ^ Q := by
  have hmain := muHat_le_of_disjoint_good_blocks (p := 3) (q := 2) (k := k)
    (by omega) (by omega) (by decide) (mPre := 18) (dCore := 3) (by omega)
    (β := 1 / 20000) (r0 := 962219 / 1000000) (by norm_num) (by norm_num)
    (fun θpre θcore h1 h2 h3 _ hM _ hf => mahler32_good_block_contraction θpre θcore h1 h2 h3 hM hf)
    r Q js hbounds hdist hsep
  have hC1_le : (((1 + (2 : ℝ) * (1 / 20000 : ℝ)) * (1 + K_pq 3 2 * (1 / 20000 : ℝ))) /
      ((2 : ℝ) * (1 / 20000 : ℝ))) ≤ 20013 := by
    unfold K_pq; norm_num
  exact le_trans hmain (mul_le_mul_of_nonneg_right hC1_le (by positivity))

end PaperI
end AdelicTransferMathlib
