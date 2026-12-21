import AdelicTransferMathlib.PaperI.ComplexOp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# Paper I — Module 2: Run-Length Logarithmic Decay & Subgroup Poisson Summation (`LogAndPoisson`)

End-to-end Mathlib formalization of Steps 5–6 of Paper I:
1. Exact `q`-adic valuation `vq q k r` on `ZMod (q^k)` (prime and composite `q`), exact `v_t(r)`
   identity, and bridge from pure-core `near_zero_run_bound_all_pq` (`p^(t1 - t0) < q^t1`) to
   `Real.log`: `rho p q * t1 < t0` with `rho p q = 1 - log q / log p ∈ (0, 1/2)`.
2. Disjoint good-block extraction (`Q ≥ ⌊log(k / (v + C0)) / log(1 / rho)⌋`) and uniform
   pointwise Fourier decay `‖muHat p q k r‖ ≤ C2 * ((vq q k r + C0) / k) ^ c2` for ALL
   `k ≥ 1` and ALL `r ∈ ZMod (q^k) \ {0}`.
3. Positive-Fourier Fejér kernel `fejerW` on `ZMod (q^k)`, exact character orthogonality,
   exact Fourier inversion, 3-line subgroup Poisson summation over `H_v = q^v Z / q^k Z`
   (valid for both prime and composite `q`), and convergent geometric shell sum.
-/

namespace AdelicTransferMathlib
namespace PaperI

open scoped BigOperators
open Complex Real Set Finset

/-! ## Section 0: `QRat ↔ ℝ` Equivalence & Strict-Order Bridges -/

lemma qratToReal_eqv_iff {x y : AdelicTransfer.QRat} :
    qratToReal x = qratToReal y ↔ AdelicTransfer.QRat.eqv x y := by
  constructor
  · intro h
    unfold qratToReal at h
    rw [div_eq_div_iff (ne_of_gt (qratToReal_den_pos x)) (ne_of_gt (qratToReal_den_pos y))] at h
    unfold AdelicTransfer.QRat.eqv
    have h' : ((x.num * (y.den : ℤ) : ℤ) : ℝ) = ((y.num * (x.den : ℤ) : ℤ) : ℝ) := by
      simpa [Int.cast_mul, Int.cast_natCast] using h
    exact_mod_cast h'
  · exact qratToReal_eqv

lemma qratToReal_lt_iff {x y : AdelicTransfer.QRat} :
    qratToReal x < qratToReal y ↔ x < y := by
  constructor
  · intro h
    unfold qratToReal at h
    rw [div_lt_div_iff₀ (qratToReal_den_pos x) (qratToReal_den_pos y)] at h
    have h' : ((x.num * (y.den : ℤ) : ℤ) : ℝ) < ((y.num * (x.den : ℤ) : ℤ) : ℝ) := by
      simpa [Int.cast_mul, Int.cast_natCast] using h
    exact_mod_cast h'
  · exact qratToReal_lt

/-! ## Section 1: Exact `v_q(r)` Valuation & Contiguous Near-Zero Run Contraction -/

/-- Exact `q`-adic valuation `v_q(r) = max {v < k : q^v ∣ r.val}` on `ZMod (q^k)`. -/
def vq (q k : ℕ) (r : ZMod (q ^ k)) : ℕ :=
  ((Finset.range k).filter (fun v => q ^ v ∣ r.val)).sup id

lemma nat_finset_sup_mem {S : Finset ℕ} (hS : S.Nonempty) : S.sup id ∈ S := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · rw [Finset.sup_insert]
      rcases le_total a (s.sup id) with hle | hge
      · have heq : id a ⊔ s.sup id = s.sup id := max_eq_right hle
        rw [heq]
        exact Finset.mem_insert_of_mem (ih hs)
      · have heq : id a ⊔ s.sup id = a := max_eq_left hge
        rw [heq]
        exact Finset.mem_insert_self a s

lemma vq_spec {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) {r : ZMod (q ^ k)} (hr : r ≠ 0) :
    vq q k r < k ∧ q ^ (vq q k r) ∣ r.val ∧
      ∀ v : ℕ, vq q k r < v → v ≤ k → ¬ (q ^ v ∣ r.val) := by
  set S : Finset ℕ := (Finset.range k).filter (fun v => q ^ v ∣ r.val)
  have h0mem : 0 ∈ S := by
    simp [S]
    omega
  have hS_ne : S.Nonempty := ⟨0, h0mem⟩
  have hmem : vq q k r ∈ S := nat_finset_sup_mem hS_ne
  have hmem' := Finset.mem_filter.mp hmem
  refine ⟨Finset.mem_range.mp hmem'.1, hmem'.2, ?_⟩
  intro v hgt hvle hdvd
  rcases eq_or_lt_of_le hvle with heq | hvlt
  · rw [heq] at hdvd
    have hMpos : 0 < q ^ k := Nat.pow_pos (by omega)
    have : NeZero (q ^ k) := ⟨ne_of_gt hMpos⟩
    have hrval_pos : 0 < r.val := Nat.pos_of_ne_zero fun h0 => hr ((ZMod.val_eq_zero r).mp h0)
    have hrval_lt : r.val < q ^ k := ZMod.val_lt r
    have hle := Nat.le_of_dvd hrval_pos hdvd
    omega
  · have hvmem : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hvlt, hdvd⟩
    have hvle_sup : v ≤ vq q k r := Finset.le_sup (f := id) hvmem
    omega

/-- Run-length contraction ratio `ρ_{p,q} = 1 - log q / log p ∈ (0, 1/2)`. -/
noncomputable def rho (p q : ℕ) : ℝ :=
  1 - Real.log (q : ℝ) / Real.log (p : ℝ)

lemma rho_bounds {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2) :
    0 < rho p q ∧ rho p q < 1 / 2 := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have hppos : (0 : ℝ) < (p : ℝ) := cast_p_pos hq hqp
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hlog_lt : Real.log (q : ℝ) < Real.log (p : ℝ) :=
    Real.log_lt_log hqpos (by exact_mod_cast hqp)
  have hlog_lt2 : Real.log (p : ℝ) < 2 * Real.log (q : ℝ) := by
    have h1 : Real.log (p : ℝ) < Real.log ((q : ℝ) ^ 2) :=
      Real.log_lt_log hppos (by exact_mod_cast hpq2)
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  unfold rho
  constructor
  · have : Real.log (q : ℝ) / Real.log (p : ℝ) < 1 := (div_lt_one hlogp_pos).mpr hlog_lt
    linarith
  · have : (1 / 2 : ℝ) < Real.log (q : ℝ) / Real.log (p : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hlogp_pos]; linarith
    linarith

/-- Reversed angle sequence `v_t(r) = (r.val * M_k / q) * (p / q)^t`. -/
noncomputable def vt (p q k : ℕ) (r : ZMod (q ^ k)) (t : ℕ) : ℝ :=
  ((r.val : ℝ) * (Mk p q k : ℝ) / (q : ℝ)) * (((p : ℝ) / (q : ℝ)) ^ t)

lemma vt_eq_thetaSeq {p q k : ℕ} (r : ZMod (q ^ k)) {t : ℕ} (ht : t < k) :
    vt p q k r t = thetaSeq p q k r (k - 1 - t) := by
  unfold vt thetaSeq
  have heq : k - 1 - (k - 1 - t) = t := by omega
  rw [heq]

/-- **Contiguous Near-Zero Run Contraction (Step 5)**:
For any `r ∈ ZMod (q^k) \ {0}` and `vq q k r ≤ t0 ≤ t1 < k`, if `‖v_t(r)‖_𝕋 < 1 / (p + q)`
on `[t0, t1]`, then `ρ_{p,q} * t1 < t0`.
Directly bridges `AdelicTransfer.PaperI.near_zero_run_bound_all_pq` to `Real.log`. -/
theorem near_zero_run_contraction {p q k : ℕ} (hq : 2 ≤ q) (hqp : q < p)
    (hcop : Nat.Coprime p q) (hk : 1 ≤ k) {r : ZMod (q ^ k)} (hr : r ≠ 0)
    {t0 t1 : ℕ} (hv : vq q k r ≤ t0) (ht01 : t0 ≤ t1) (ht1k : t1 < k)
    (hsmall : ∀ t : ℕ, t0 ≤ t → t ≤ t1 → distInt (vt p q k r t) < deltaStar p q) :
    rho p q * (t1 : ℝ) < (t0 : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
  have hppos : (0 : ℝ) < (p : ℝ) := cast_p_pos hq hqp
  let n : ℕ → ℤ := fun t => round (vt p q k r t)
  let η : ℕ → AdelicTransfer.QRat := fun t =>
    AdelicTransfer.QRat.ofInt ((r.val : ℤ) * (Mk p q k : ℤ) * (p : ℤ) ^ t) /
      (AdelicTransfer.QRat.ofNat q ^ (t + 1)) - AdelicTransfer.QRat.ofInt (n t)
  have hη_real : ∀ t : ℕ, qratToReal (η t) = vt p q k r t - (n t : ℝ) := by
    intro t
    simp only [η, qratToReal_sub, qratToReal_div, qratToReal_ofInt, qratToReal_pow, qratToReal_ofNat]
    unfold vt
    push_cast
    rw [div_pow, pow_succ']
    field_simp [ne_of_gt hqpos]
  have h_small_qrat : ∀ t : ℕ, t0 ≤ t → t ≤ t1 →
      AdelicTransfer.QRat.abs (η t) < 1 / AdelicTransfer.QRat.ofNat (p + q) := by
    intro t ht0 htt1
    rw [← qratToReal_lt_iff, qratToReal_abs, hη_real t, qratToReal_div, qratToReal_one,
        qratToReal_ofNat]
    have hst := hsmall t ht0 htt1
    simpa [distInt, n, deltaStar, Nat.cast_add] using hst
  have h_rec_qrat : ∀ t : ℕ, t0 ≤ t → t < t1 →
      AdelicTransfer.QRat.eqv
        (AdelicTransfer.QRat.ofInt ((q : ℤ) * n (t + 1) - (p : ℤ) * n t))
        (AdelicTransfer.QRat.ofNat p * η t - AdelicTransfer.QRat.ofNat q * η (t + 1)) := by
    intro t _ _
    rw [← qratToReal_eqv_iff]
    simp only [qratToReal_ofInt, qratToReal_sub, qratToReal_mul, qratToReal_ofNat, hη_real]
    have hvt_step : (q : ℝ) * vt p q k r (t + 1) = (p : ℝ) * vt p q k r t := by
      unfold vt
      rw [pow_succ]
      field_simp [ne_of_gt hqpos]
    push_cast
    linarith
  have hndvd : ¬ (((q ^ (t0 + 1) : ℤ)) ∣ (r.val : ℤ)) := by
    intro hdvd
    have hdvd_nat : q ^ (t0 + 1) ∣ r.val := by
      have h1 : ((q ^ (t0 + 1) : ℕ) : ℤ) ∣ (r.val : ℤ) := by
        simpa [Int.natCast_pow] using hdvd
      exact Int.ofNat_dvd.mp h1
    exact (vq_spec hq hk hr).2.2 (t0 + 1) (by omega) (by omega) hdvd_nat
  have h_lb_qrat : 1 / (AdelicTransfer.QRat.ofNat q ^ (t0 + 1)) ≤ AdelicTransfer.QRat.abs (η t0) :=
    AdelicTransfer.PaperI.coprime_remainder_lower_bound p q (Mk p q k) t0 (r.val : ℤ) (n t0)
      hq hcop (Mk_coprime_q hq hk hcop) hndvd
  have hcore := AdelicTransfer.PaperI.near_zero_run_bound_all_pq p q t0 t1 hq hqp hcop ht01
    n η h_small_qrat h_rec_qrat h_lb_qrat
  have hnat_lt : p ^ (t1 - t0) < q ^ t1 := hcore.2.2
  have hreal_lt : (p : ℝ) ^ (t1 - t0) < (q : ℝ) ^ t1 := by exact_mod_cast hnat_lt
  have hlog_lt : Real.log ((p : ℝ) ^ (t1 - t0)) < Real.log ((q : ℝ) ^ t1) :=
    Real.log_lt_log (by positivity) hreal_lt
  rw [Real.log_pow, Real.log_pow, Nat.cast_sub ht01] at hlog_lt
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  unfold rho
  rw [sub_mul, one_mul, div_mul_eq_mul_div, sub_lt_iff_lt_add, ← sub_lt_iff_lt_add']
  rw [lt_div_iff₀ hlogp_pos]
  linarith

/-! ## Section 2: Disjoint Good Block Extraction & Uniform Pointwise Fourier Decay -/

/-- Auxiliary shift constant `B = (m_tot + 1) / (1 - ρ)` in the `a_i` recursion. -/
noncomputable def B_param (p q mPre dCore : ℕ) : ℝ :=
  (((mPre + dCore : ℕ) : ℝ) + 1) / (1 - rho p q)

/-- Shift constant `C_0 = d_core + ρ B`. -/
noncomputable def C0_param (p q mPre dCore : ℕ) : ℝ :=
  (dCore : ℝ) + rho p q * B_param p q mPre dCore

lemma C0_param_pos {p q mPre dCore : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2)
    (hdCore : 1 ≤ dCore) : 0 < C0_param p q mPre dCore := by
  have hρ := rho_bounds hq hqp hpq2
  have hρpos : 0 < rho p q := hρ.1
  have h1mρ : 0 < 1 - rho p q := by linarith
  have hB : 0 < B_param p q mPre dCore := by unfold B_param; positivity
  unfold C0_param
  have hd : (0 : ℝ) < (dCore : ℝ) := by exact_mod_cast (by omega : 0 < dCore)
  positivity

/-- Descending block endpoint sequence `a_0 = k - 1 - m_pre`, `a_{i+1} = ⌊ρ a_i⌋ - m_tot`. -/
noncomputable def aSeq (p q k mPre dCore : ℕ) : ℕ → ℤ
  | 0 => (k : ℤ) - 1 - (mPre : ℤ)
  | i + 1 => Int.floor (rho p q * (aSeq p q k mPre dCore i : ℝ)) - ((mPre + dCore : ℕ) : ℤ)

lemma aSeq_lower_bound {p q k mPre dCore : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2)
    (hdCore : 1 ≤ dCore) :
    ∀ i : ℕ, (rho p q) ^ i * (k : ℝ) - B_param p q mPre dCore < (aSeq p q k mPre dCore i : ℝ) := by
  have hρ := rho_bounds hq hqp hpq2
  have h1mρ : 0 < 1 - rho p q := by linarith
  have hB_gt : ((mPre : ℝ) + 1) < B_param p q mPre dCore := by
    unfold B_param
    rw [lt_div_iff₀ h1mρ]
    have hd : (1 : ℝ) ≤ (dCore : ℝ) := by exact_mod_cast hdCore
    push_cast
    nlinarith
  intro i
  induction i with
  | zero =>
    simp only [aSeq, pow_zero, one_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    linarith
  | succ i ih =>
    simp only [aSeq, Int.cast_sub, Int.cast_natCast]
    have hfl : rho p q * (aSeq p q k mPre dCore i : ℝ) - 1 <
        (Int.floor (rho p q * (aSeq p q k mPre dCore i : ℝ)) : ℝ) :=
      Int.sub_one_lt_floor _
    have hBid : B_param p q mPre dCore - (((mPre + dCore : ℕ) : ℝ) + 1) =
        rho p q * B_param p q mPre dCore := by
      unfold B_param
      field_simp [ne_of_gt h1mρ]
      ring
    have hmul : rho p q * ((rho p q) ^ i * (k : ℝ) - B_param p q mPre dCore) <
        rho p q * (aSeq p q k mPre dCore i : ℝ) :=
      mul_lt_mul_of_pos_left ih hρ.1
    rw [pow_succ']
    linarith

lemma aSeq_le_top {p q k mPre dCore : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2)
    (hk : mPre + 1 ≤ k) :
    ∀ i : ℕ, aSeq p q k mPre dCore i ≤ (k : ℤ) - 1 - (mPre : ℤ) := by
  have hρ := rho_bounds hq hqp hpq2
  intro i
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    simp only [aSeq]
    rcases le_or_gt (0 : ℤ) (aSeq p q k mPre dCore i) with hnn | hneg
    · have haR : (0 : ℝ) ≤ (aSeq p q k mPre dCore i : ℝ) := by exact_mod_cast hnn
      have hle : rho p q * (aSeq p q k mPre dCore i : ℝ) ≤ (aSeq p q k mPre dCore i : ℝ) := by
        nlinarith
      have hfl : Int.floor (rho p q * (aSeq p q k mPre dCore i : ℝ)) ≤ aSeq p q k mPre dCore i :=
        Int.floor_le_iff.mpr (by linarith)
      omega
    · have haR : (aSeq p q k mPre dCore i : ℝ) < 0 := by exact_mod_cast hneg
      have hlt0 : rho p q * (aSeq p q k mPre dCore i : ℝ) < 0 := mul_neg_of_pos_of_neg hρ.1 haR
      have hfl : Int.floor (rho p q * (aSeq p q k mPre dCore i : ℝ)) ≤ 0 :=
        Int.floor_le_iff.mpr (by norm_num; linarith)
      omega

/-- **Disjoint Good Block Extraction**:
Whenever `(vq q k r : ℝ) + C0_param p q mPre dCore ≤ (rho p q) ^ Q * (k : ℝ)`,
there exist `Q` pairwise disjoint good blocks inside `[0, k - 1]`. -/
theorem extract_disjoint_good_blocks {p q k mPre dCore : ℕ}
    (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2) (hcop : Nat.Coprime p q)
    (hk : 1 ≤ k) (hdCore : 1 ≤ dCore) {r : ZMod (q ^ k)} (hr : r ≠ 0)
    {Q : ℕ} (hQ : (vq q k r : ℝ) + C0_param p q mPre dCore ≤ (rho p q) ^ Q * (k : ℝ)) :
    ∃ js : Fin Q → ℕ,
      (∀ i : Fin Q, mPre ≤ js i ∧ js i + dCore ≤ k) ∧
      (∀ i : Fin Q, deltaStar p q ≤ distInt (thetaSeq p q k r (js i))) ∧
      (∀ (i : ℕ) (hi : i + 1 < Q), js ⟨i, by omega⟩ + (mPre + dCore) ≤ js ⟨i + 1, hi⟩) := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQpos
  · exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun _ hi => by omega⟩
  have hρ := rho_bounds hq hqp hpq2
  -- First show k ≥ mPre + 1 (in fact k > B_param > mPre + 1)
  have hk_big : mPre + 1 ≤ k := by
    have h1 : (vq q k r : ℝ) + C0_param p q mPre dCore ≤ (rho p q) ^ Q * (k : ℝ) := hQ
    have hρQ_le : (rho p q) ^ Q ≤ rho p q := by
      have hQ1 : Q = (Q - 1) + 1 := by omega
      rw [hQ1, pow_succ]
      exact mul_le_of_le_one_left hρ.1.le (pow_le_one₀ hρ.1.le (by linarith))
    have hB_gt : (mPre : ℝ) + 1 < B_param p q mPre dCore := by
      unfold B_param
      have h1mρ : 0 < 1 - rho p q := by linarith
      rw [lt_div_iff₀ h1mρ]
      have hd : (1 : ℝ) ≤ (dCore : ℝ) := by exact_mod_cast hdCore
      push_cast; nlinarith
    have hC0 : rho p q * B_param p q mPre dCore < C0_param p q mPre dCore := by
      unfold C0_param
      have hd : (0 : ℝ) < (dCore : ℝ) := by exact_mod_cast (by omega : 0 < dCore)
      linarith
    have hρk : rho p q * B_param p q mPre dCore < rho p q * (k : ℝ) := by
      have hkn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hvn : (0 : ℝ) ≤ (vq q k r : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hBk : B_param p q mPre dCore < (k : ℝ) := lt_of_mul_lt_mul_left hρk hρ.1.le
    have hmk : ((mPre + 1 : ℕ) : ℝ) < (k : ℝ) := by push_cast; linarith
    have hnat : mPre + 1 < k := by exact_mod_cast hmk
    omega
  -- For every i < Q, the interval [⌊ρ a_i⌋, a_i] lies in [max(v, dCore), k - 1 - mPre]
  -- and contains a good step t_i with distInt (vt t_i) ≥ δ_*
  have hex_t : ∀ i : Fin Q, ∃ t : ℕ,
      Int.floor (rho p q * (aSeq p q k mPre dCore i : ℝ)) ≤ (t : ℤ) ∧
      (t : ℤ) ≤ aSeq p q k mPre dCore i ∧
      vq q k r ≤ t ∧ dCore ≤ t ∧ t ≤ k - 1 - mPre ∧
      deltaStar p q ≤ distInt (vt p q k r t) := by
    intro i
    have hi1 : (i : ℕ) + 1 ≤ Q := i.isLt
    have hρpow : (rho p q) ^ Q ≤ (rho p q) ^ ((i : ℕ) + 1) :=
      pow_le_pow_of_le_one hρ.1.le (by linarith) hi1
    have hstep_lb : (vq q k r : ℝ) + C0_param p q mPre dCore ≤
        (rho p q) ^ ((i : ℕ) + 1) * (k : ℝ) :=
      le_trans hQ (mul_le_mul_of_nonneg_right hρpow (Nat.cast_nonneg k))
    have ha_lb := aSeq_lower_bound (k := k) (mPre := mPre) (dCore := dCore) hq hqp hpq2 hdCore i
    have hρa_gt : ((vq q k r + dCore : ℕ) : ℝ) < rho p q * (aSeq p q k mPre dCore i : ℝ) := by
      have h1 := mul_lt_mul_of_pos_left ha_lb hρ.1
      rw [mul_sub, ← mul_assoc, ← pow_succ'] at h1
      unfold C0_param at hstep_lb
      push_cast at h1 hstep_lb ⊢
      linarith
    have hfl_ge : ((vq q k r + dCore : ℕ) : ℤ) ≤ Int.floor (rho p q * (aSeq p q k mPre dCore i : ℝ)) :=
      Int.le_floor.mpr (by exact_mod_cast hρa_gt.le)
    have ha_pos : (0 : ℝ) < (aSeq p q k mPre dCore i : ℝ) := by
      have h1 : (0 : ℝ) < ((vq q k r + dCore : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < vq q k r + dCore)
      nlinarith
    have hfl_le_a : Int.floor (rho p q * (aSeq p q k mPre dCore i : ℝ)) ≤ aSeq p q k mPre dCore i := by
      have : rho p q * (aSeq p q k mPre dCore i : ℝ) < (aSeq p q k mPre dCore i : ℝ) := by nlinarith
      exact Int.floor_le_iff.mpr (by linarith)
    have ha_le_top := aSeq_le_top (k := k) (mPre := mPre) (dCore := dCore) hq hqp hpq2 hk_big i
    set tlo : ℕ := (Int.floor (rho p q * (aSeq p q k mPre dCore i : ℝ))).toNat
    set thi : ℕ := (aSeq p q k mPre dCore i).toNat
    have htlo_cast : (tlo : ℤ) = Int.floor (rho p q * (aSeq p q k mPre dCore i : ℝ)) :=
      Int.toNat_of_nonneg (by omega)
    have hthi_cast : (thi : ℤ) = aSeq p q k mPre dCore i :=
      Int.toNat_of_nonneg (by omega)
    have htlo_le_thi : tlo ≤ thi := by omega
    have hthi_lt_k : thi < k := by omega
    have hv_le_tlo : vq q k r ≤ tlo := by omega
    -- By contradiction using near_zero_run_contraction: not all t ∈ [tlo, thi] are small
    have hex_good : ∃ t : ℕ, tlo ≤ t ∧ t ≤ thi ∧ deltaStar p q ≤ distInt (vt p q k r t) := by
      by_contra hall
      push Not at hall
      have hcontr := near_zero_run_contraction hq hqp hcop hk hr hv_le_tlo htlo_le_thi hthi_lt_k
        (fun t h1 h2 => hall t h1 h2)
      have hfl_le : (tlo : ℝ) ≤ rho p q * (thi : ℝ) := by
        have h1 : (tlo : ℝ) = (Int.floor (rho p q * (aSeq p q k mPre dCore i : ℝ)) : ℝ) := by
          exact_mod_cast htlo_cast
        have h2 : (thi : ℝ) = (aSeq p q k mPre dCore i : ℝ) := by exact_mod_cast hthi_cast
        rw [h1, h2]
        exact Int.floor_le _
      linarith
    obtain ⟨t, ht1, ht2, htdist⟩ := hex_good
    exact ⟨t, by omega, by omega, by omega, by omega, by omega, htdist⟩
  choose ts hts using hex_t
  refine ⟨fun i => k - 1 - ts i, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    have h := hts i
    omega
  · intro i
    dsimp only
    have h := hts i
    have hlt : ts i < k := by omega
    rw [← vt_eq_thetaSeq r hlt]
    exact h.2.2.2.2.2
  · intro i hi
    dsimp only
    have h1 := hts ⟨i, by omega⟩
    have h2 := hts ⟨i + 1, hi⟩
    have hstep : aSeq p q k mPre dCore (i + 1) =
        Int.floor (rho p q * (aSeq p q k mPre dCore i : ℝ)) - ((mPre + dCore : ℕ) : ℤ) := rfl
    have ht_sep : ts ⟨i + 1, hi⟩ + (mPre + dCore) ≤ ts ⟨i, by omega⟩ := by
      have h1a : Int.floor (rho p q * (aSeq p q k mPre dCore i : ℝ)) ≤ (ts ⟨i, by omega⟩ : ℤ) := h1.1
      have h2b : (ts ⟨i + 1, hi⟩ : ℤ) ≤ aSeq p q k mPre dCore (i + 1) := h2.2.1
      rw [hstep] at h2b
      omega
    have ht1_lt : ts ⟨i, by omega⟩ < k := by omega
    omega

/-- Pointwise Fourier decay exponent `c_2 = -log r_0 / log(1 / ρ)`. -/
noncomputable def c2_param (p q : ℕ) (r0 : ℝ) : ℝ :=
  -Real.log r0 / Real.log (1 / rho p q)

lemma c2_param_pos {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2)
    {r0 : ℝ} (hr0_pos : 0 < r0) (hr0_lt1 : r0 < 1) :
    0 < c2_param p q r0 := by
  have hρ := rho_bounds hq hqp hpq2
  have h1ρ : 1 < 1 / rho p q := (one_lt_div hρ.1).mpr (by linarith)
  have hden : 0 < Real.log (1 / rho p q) := Real.log_pos h1ρ
  have hnum : 0 < -Real.log r0 := neg_pos.mpr (Real.log_neg hr0_pos hr0_lt1)
  unfold c2_param
  exact div_pos hnum hden

/-- **Uniform Pointwise Fourier Decay (Step 5, Equation DECAY)**:
Valid for ALL `k ≥ 1` and ALL `r ∈ ZMod (q^k) \ {0}` (with zero cutoff!), parameterized
by any good-block contraction parameters `(mPre, dCore, r0, C1)`. -/
theorem uniform_fourier_decay {p q mPre dCore : ℕ}
    (hq : 2 ≤ q) (hqp : q < p) (hpq2 : p < q ^ 2) (hcop : Nat.Coprime p q)
    (hdCore : 1 ≤ dCore) {r0 C1 : ℝ} (hr0_pos : 0 < r0) (hr0_lt1 : r0 < 1) (hC1 : 1 ≤ C1)
    (hblocks : ∀ (k : ℕ) (r : ZMod (q ^ k)) (Q : ℕ) (js : Fin Q → ℕ),
      (∀ i : Fin Q, mPre ≤ js i ∧ js i + dCore ≤ k) →
      (∀ i : Fin Q, deltaStar p q ≤ distInt (thetaSeq p q k r (js i))) →
      (∀ (i : ℕ) (hi : i + 1 < Q), js ⟨i, by omega⟩ + (mPre + dCore) ≤ js ⟨i + 1, hi⟩) →
      ‖muHat p q k r‖ ≤ C1 * r0 ^ Q)
    {k : ℕ} (hk : 1 ≤ k) {r : ZMod (q ^ k)} (hr : r ≠ 0) :
    ‖muHat p q k r‖ ≤
      (C1 / r0) * (((vq q k r : ℝ) + C0_param p q mPre dCore) / (k : ℝ)) ^ (c2_param p q r0) := by
  have hρ := rho_bounds hq hqp hpq2
  have hC0_pos : 0 < C0_param p q mPre dCore := C0_param_pos hq hqp hpq2 hdCore
  have hc2_pos : 0 < c2_param p q r0 := c2_param_pos hq hqp hpq2 hr0_pos hr0_lt1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hvC0_pos : 0 < (vq q k r : ℝ) + C0_param p q mPre dCore := by positivity
  have h1ρ : 1 < 1 / rho p q := (one_lt_div hρ.1).mpr (by linarith)
  have hlog1ρ_pos : 0 < Real.log (1 / rho p q) := Real.log_pos h1ρ
  set V : ℝ := (vq q k r : ℝ) + C0_param p q mPre dCore
  rcases le_or_gt V (k : ℝ) with hVk | hkV
  · -- Regime 1: V ≤ k, extract Q = ⌊log(k / V) / log(1 / ρ)⌋₊ disjoint good blocks
    set x : ℝ := Real.log ((k : ℝ) / V) / Real.log (1 / rho p q)
    have hx_nn : 0 ≤ x := div_nonneg (Real.log_nonneg ((one_le_div hvC0_pos).mpr hVk)) hlog1ρ_pos.le
    set Q : ℕ := Nat.floor x
    have hQ_le : (Q : ℝ) ≤ x := Nat.floor_le hx_nn
    have hQ_gt : x < (Q : ℝ) + 1 := Nat.lt_floor_add_one x
    have hρQ : V ≤ (rho p q) ^ Q * (k : ℝ) := by
      have hmul : (Q : ℝ) * Real.log (1 / rho p q) ≤ Real.log ((k : ℝ) / V) := by
        have h1 := mul_le_mul_of_nonneg_right hQ_le hlog1ρ_pos.le
        rwa [div_mul_cancel₀ _ (ne_of_gt hlog1ρ_pos)] at h1
      have hexp := Real.exp_le_exp.mpr hmul
      rw [Real.exp_nat_mul, Real.exp_log (by positivity),
          Real.exp_log (div_pos hk_pos hvC0_pos)] at hexp
      rw [one_div_pow, div_le_div_iff₀ (pow_pos hρ.1 Q) hvC0_pos] at hexp
      linarith
    obtain ⟨js, hb, hd, hs⟩ := extract_disjoint_good_blocks hq hqp hpq2 hcop hk hdCore hr hρQ
    have hdecay := hblocks k r Q js hb hd hs
    have hr0Q : r0 ^ Q ≤ (1 / r0) * (V / (k : ℝ)) ^ (c2_param p q r0) := by
      have hlogr0_neg : Real.log r0 < 0 := Real.log_neg hr0_pos hr0_lt1
      have hexp_le : ((Q : ℝ) + 1) * Real.log r0 ≤ x * Real.log r0 :=
        mul_le_mul_of_nonpos_right hQ_gt.le hlogr0_neg.le
      have hrpow_eq : (V / (k : ℝ)) ^ (c2_param p q r0) = Real.exp (x * Real.log r0) := by
        rw [Real.rpow_def_of_pos (div_pos hvC0_pos hk_pos)]
        congr 1
        have hlog_inv : Real.log (V / (k : ℝ)) = -Real.log ((k : ℝ) / V) := by
          rw [← Real.log_inv, inv_div]
        rw [hlog_inv]
        unfold c2_param
        simp only [x]
        ring
      have hr0_Q1 : r0 ^ (Q + 1) ≤ (V / (k : ℝ)) ^ (c2_param p q r0) := by
        rw [hrpow_eq]
        have h1 : r0 ^ (Q + 1) = Real.exp (((Q : ℝ) + 1) * Real.log r0) := by
          rw [← Nat.cast_succ, Real.exp_nat_mul, Real.exp_log hr0_pos]
        rw [h1]
        exact Real.exp_le_exp.mpr hexp_le
      calc r0 ^ Q = (1 / r0) * r0 ^ (Q + 1) := by rw [pow_succ]; field_simp [ne_of_gt hr0_pos]
        _ ≤ (1 / r0) * (V / (k : ℝ)) ^ (c2_param p q r0) :=
            mul_le_mul_of_nonneg_left hr0_Q1 (by positivity)
    calc ‖muHat p q k r‖ ≤ C1 * r0 ^ Q := hdecay
      _ ≤ C1 * ((1 / r0) * (V / (k : ℝ)) ^ (c2_param p q r0)) :=
          mul_le_mul_of_nonneg_left hr0Q (by linarith)
      _ = (C1 / r0) * (V / (k : ℝ)) ^ (c2_param p q r0) := by ring
  · -- Regime 2: k < V, so (V / k)^c2 > 1 and C1 / r0 > 1 ≥ ‖muHat‖
    have hcard_pos : 0 < (SigmaZ p q k).card := by
      have hlb := (SigmaZ_card_bounds hq hqp hcop (k := k)).1
      have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
      have hppos : (0 : ℝ) < (p : ℝ) := cast_p_pos hq hqp
      have hposR : (0 : ℝ) < ((SigmaZ p q k).card : ℝ) := lt_of_lt_of_le (by positivity) hlb
      exact_mod_cast hposR
    have hle1 : ‖muHat p q k r‖ ≤ 1 := norm_muHat_le_one hcard_pos r
    have hVk_gt1 : 1 ≤ V / (k : ℝ) := (one_le_div hk_pos).mpr hkV.le
    have hrpow_ge1 : 1 ≤ (V / (k : ℝ)) ^ (c2_param p q r0) :=
      Real.one_le_rpow hVk_gt1 hc2_pos.le
    have hC2_ge1 : 1 ≤ C1 / r0 := (one_le_div hr0_pos).mpr (by linarith)
    calc ‖muHat p q k r‖ ≤ 1 := hle1
      _ = 1 * 1 := by ring
      _ ≤ (C1 / r0) * (V / (k : ℝ)) ^ (c2_param p q r0) :=
          mul_le_mul hC2_ge1 hrpow_ge1 zero_le_one (by positivity)

/-! ## Section 3: Fejér Kernel, Character Orthogonality, and 3-Line Subgroup Poisson Summation -/

/-- Exact character orthogonality on `ZMod M` for any `M ≥ 1`. -/
theorem zmod_char_orthogonality {M : ℕ} [NeZero M] (x : ZMod M) :
    ∑ r : ZMod M, eC (((r.val : ℝ) * (x.val : ℝ)) / (M : ℝ)) =
      if x = 0 then (M : ℂ) else 0 := by
  have hMpos_nat : 0 < M := NeZero.pos M
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos_nat
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  by_cases hx : x = 0
  · subst hx
    simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, eC_zero,
               Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, ↓reduceIte]
  · simp only [hx, ↓reduceIte]
    -- Show eC (x.val / M) ≠ 1 since 0 < x.val < M
    have hxpos : 0 < x.val := Nat.pos_of_ne_zero fun h0 => hx ((ZMod.val_eq_zero x).mp h0)
    have hxlt : x.val < M := ZMod.val_lt x
    have he_ne1 : eC ((x.val : ℝ) / (M : ℝ)) ≠ 1 := by
      intro h1
      obtain ⟨n, hn⟩ := (eC_eq_one_iff _).mp h1
      have hgt0 : (0 : ℝ) < (x.val : ℝ) / (M : ℝ) := div_pos (Nat.cast_pos.mpr hxpos) hMpos
      have hlt1 : (x.val : ℝ) / (M : ℝ) < 1 := (div_lt_one hMpos).mpr (by exact_mod_cast hxlt)
      have hn0 : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < (n : ℝ) by linarith)
      have hn1 : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < (1 : ℝ) by linarith)
      omega
    -- Shift sum by r ↦ r + 1
    set S : ℂ := ∑ r : ZMod M, eC (((r.val : ℝ) * (x.val : ℝ)) / (M : ℝ))
    have hshift : eC ((x.val : ℝ) / (M : ℝ)) * S = S := by
      calc eC ((x.val : ℝ) / (M : ℝ)) * S
          = ∑ r : ZMod M, eC ((x.val : ℝ) / (M : ℝ)) *
              eC (((r.val : ℝ) * (x.val : ℝ)) / (M : ℝ)) := Finset.mul_sum _ _ _
        _ = ∑ r : ZMod M, eC ((((r + 1).val : ℝ) * (x.val : ℝ)) / (M : ℝ)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← eC_add]
            have hval : (r + 1).val = (r.val + (1 : ZMod M).val) % M := ZMod.val_add r 1
            have h1val : (1 : ZMod M).val = 1 % M := by
              rw [← Nat.cast_one, ZMod.val_natCast]
            have hmod : (r + 1).val = (r.val + 1) % M := by
              rw [hval, h1val, Nat.add_mod_mod]
            have hdiv := Nat.div_add_mod (r.val + 1) M
            set m : ℕ := (r.val + 1) / M
            have harg : (x.val : ℝ) / (M : ℝ) + ((r.val : ℝ) * (x.val : ℝ)) / (M : ℝ) =
                (((r + 1).val : ℝ) * (x.val : ℝ)) / (M : ℝ) + (((m * x.val : ℕ) : ℤ) : ℝ) := by
              have hdivR : (M : ℝ) * (m : ℝ) + ((r + 1).val : ℝ) = (r.val : ℝ) + 1 := by
                rw [hmod]; exact_mod_cast hdiv
              push_cast
              field_simp [hMne]
              nlinarith
            rw [harg, eC_add_int]
        _ = S := by
            exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod M)) _ _ (fun _ => rfl)
    have hmul0 : (eC ((x.val : ℝ) / (M : ℝ)) - 1) * S = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr he_ne1)

/-- Positive-Fourier Fejér kernel on `ZMod (q^k)`:
`w(x) = (1/N) · #{(y, z) ∈ [0, 2N)^2 : y - z ≡ x (mod q^k)}`. -/
noncomputable def fejerW (q k N : ℕ) (x : ZMod (q ^ k)) : ℝ :=
  (1 / (N : ℝ)) * ∑ y ∈ Finset.range (2 * N), ∑ z ∈ Finset.range (2 * N),
    if ((y : ZMod (q ^ k)) - (z : ZMod (q ^ k))) = x then (1 : ℝ) else 0

/-- Exact nonnegative Fourier transform `ŵ(r) = (1/N) · |∑_{y < 2N} e(r y / q^k)|^2`. -/
noncomputable def fejerWHat (q k N : ℕ) (r : ZMod (q ^ k)) : ℝ :=
  (1 / (N : ℝ)) * ‖∑ y ∈ Finset.range (2 * N), charZMod q k r (y : ZMod (q ^ k))‖ ^ 2

lemma fejerW_nonneg (q k N : ℕ) (x : ZMod (q ^ k)) : 0 ≤ fejerW q k N x := by
  unfold fejerW
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_)
  split_ifs <;> norm_num

lemma fejerWHat_nonneg (q k N : ℕ) (r : ZMod (q ^ k)) : 0 ≤ fejerWHat q k N r := by
  unfold fejerWHat; positivity

lemma fejerW_zero {q k N : ℕ} (hN : 1 ≤ N) (h2N : 2 * N ≤ q ^ k) :
    fejerW q k N 0 = 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  unfold fejerW
  have hinner : ∀ y ∈ Finset.range (2 * N),
      (∑ z ∈ Finset.range (2 * N),
        if ((y : ZMod (q ^ k)) - (z : ZMod (q ^ k))) = 0 then (1 : ℝ) else 0) = 1 := by
    intro y hy
    have hylt : y < 2 * N := Finset.mem_range.mp hy
    have hiff : ∀ z ∈ Finset.range (2 * N),
        (((y : ZMod (q ^ k)) - (z : ZMod (q ^ k))) = 0) ↔ z = y := by
      intro z hz
      have hzlt : z < 2 * N := Finset.mem_range.mp hz
      rw [sub_eq_zero]
      constructor
      · intro heq
        have hval := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
        exact hval.symm
      · rintro rfl; rfl
    rw [Finset.sum_congr rfl fun z hz => if_congr (hiff z hz) rfl rfl]
    simp [hy]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  field_simp [ne_of_gt hNpos]

lemma fejerW_ge_one {q k N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) :
    1 ≤ fejerW q k N (m : ZMod (q ^ k)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  unfold fejerW
  -- Swap sum and restrict z to range N, picking y = z + m ∈ range (2 * N)
  have hsum_ge : (N : ℝ) ≤ ∑ y ∈ Finset.range (2 * N), ∑ z ∈ Finset.range (2 * N),
      if ((y : ZMod (q ^ k)) - (z : ZMod (q ^ k))) = (m : ZMod (q ^ k)) then (1 : ℝ) else 0 := by
    rw [Finset.sum_comm]
    have hsub : Finset.range N ⊆ Finset.range (2 * N) := Finset.range_mono (by omega)
    have h1 : (∑ z ∈ Finset.range N, (1 : ℝ)) ≤
        ∑ z ∈ Finset.range N, ∑ y ∈ Finset.range (2 * N),
          if ((y : ZMod (q ^ k)) - (z : ZMod (q ^ k))) = (m : ZMod (q ^ k)) then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun z hz => ?_
      have hzlt : z < N := Finset.mem_range.mp hz
      have hymem : z + m ∈ Finset.range (2 * N) := Finset.mem_range.mpr (by omega)
      have hterm : (if (((z + m : ℕ) : ZMod (q ^ k)) - (z : ZMod (q ^ k))) = (m : ZMod (q ^ k))
          then (1 : ℝ) else 0) = 1 := by
        simp
      exact le_trans (le_of_eq hterm.symm)
        (Finset.single_le_sum
          (f := fun y : ℕ => if ((y : ZMod (q ^ k)) - (z : ZMod (q ^ k))) = (m : ZMod (q ^ k))
            then (1 : ℝ) else 0)
          (fun y _ => by split_ifs <;> norm_num) hymem)
    have h2 : (∑ z ∈ Finset.range N, ∑ y ∈ Finset.range (2 * N),
          if ((y : ZMod (q ^ k)) - (z : ZMod (q ^ k))) = (m : ZMod (q ^ k)) then (1 : ℝ) else 0) ≤
        ∑ z ∈ Finset.range (2 * N), ∑ y ∈ Finset.range (2 * N),
          if ((y : ZMod (q ^ k)) - (z : ZMod (q ^ k))) = (m : ZMod (q ^ k)) then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ =>
        Finset.sum_nonneg fun y _ => by split_ifs <;> norm_num
    have hcard : (∑ _z ∈ Finset.range N, (1 : ℝ)) = (N : ℝ) := by simp
    linarith
  calc (1 : ℝ) = (1 / (N : ℝ)) * (N : ℝ) := by field_simp [ne_of_gt hNpos]
    _ ≤ (1 / (N : ℝ)) * ∑ y ∈ Finset.range (2 * N), ∑ z ∈ Finset.range (2 * N),
          if ((y : ZMod (q ^ k)) - (z : ZMod (q ^ k))) = (m : ZMod (q ^ k)) then (1 : ℝ) else 0 :=
        mul_le_mul_of_nonneg_left hsum_ge (by positivity)

/-- Support annihilator property (prime AND composite `q`):
if `2 * N ≤ q^(k - v)`, `q^(k - v) ∣ x.val`, and `fejerW q k N x ≠ 0`, then `x = 0`. -/
lemma fejerW_eq_zero_of_dvd {q k N v : ℕ} (hq : 2 ≤ q) (hvk : v ≤ k) (h2N : 2 * N ≤ q ^ (k - v))
    {x : ZMod (q ^ k)} (hdvd : q ^ (k - v) ∣ x.val) (hne : fejerW q k N x ≠ 0) :
    x = 0 := by
  have hMpos : 0 < q ^ k := Nat.pow_pos (by omega)
  have : NeZero (q ^ k) := ⟨ne_of_gt hMpos⟩
  -- Since fejerW q k N x ≠ 0, there exist y, z < 2*N with (y : ZMod (q^k)) - (z : ZMod (q^k)) = x
  have hex : ∃ y ∈ Finset.range (2 * N), ∃ z ∈ Finset.range (2 * N),
      ((y : ZMod (q ^ k)) - (z : ZMod (q ^ k))) = x := by
    by_contra hall
    push Not at hall
    apply hne
    unfold fejerW
    have h0 : (∑ y ∈ Finset.range (2 * N), ∑ z ∈ Finset.range (2 * N),
        if ((y : ZMod (q ^ k)) - (z : ZMod (q ^ k))) = x then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun y hy => Finset.sum_eq_zero fun z hz => ?_
      simp [hall y hy z hz]
    rw [h0, mul_zero]
  obtain ⟨y, hy, z, hz, heq⟩ := hex
  have hylt : y < q ^ (k - v) := lt_of_lt_of_le (Finset.mem_range.mp hy) h2N
  have hzlt : z < q ^ (k - v) := lt_of_lt_of_le (Finset.mem_range.mp hz) h2N
  have hcast_eq : (y : ZMod (q ^ k)) = ((z + x.val : ℕ) : ZMod (q ^ k)) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ← heq]
    ring
  have hmodk : y ≡ z + x.val [MOD q ^ k] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast_eq
  have hdvd_pow : q ^ (k - v) ∣ q ^ k := Nat.pow_dvd_pow q (by omega)
  have hmodkv : y ≡ z + x.val [MOD q ^ (k - v)] := hmodk.of_dvd hdvd_pow
  have hmod_z : y ≡ z [MOD q ^ (k - v)] := by
    have hzx : z + x.val ≡ z [MOD q ^ (k - v)] := by
      simpa [Nat.add_zero] using (Nat.ModEq.refl z).add (Nat.modEq_zero_iff_dvd.mpr hdvd)
    exact hmodkv.trans hzx
  unfold Nat.ModEq at hmod_z
  rw [Nat.mod_eq_of_lt hylt, Nat.mod_eq_of_lt hzlt] at hmod_z
  rw [← heq, hmod_z, sub_self]

/-- Exact Fourier transform identity: `∑ x, fejerW x * charZMod r x = fejerWHat r`. -/
theorem fejerWHat_eq_fourier_sum {q k N : ℕ} [NeZero (q ^ k)] (hq : 2 ≤ q) (r : ZMod (q ^ k)) :
    ∑ x : ZMod (q ^ k), ((fejerW q k N x : ℝ) : ℂ) * charZMod q k r x =
      ((fejerWHat q k N r : ℝ) : ℂ) := by
  unfold fejerW fejerWHat
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hswap1 : ∑ y ∈ Finset.range (2 * N), ∑ x : ZMod (q ^ k),
        ∑ z ∈ Finset.range (2 * N),
          ((if (y : ZMod (q ^ k)) - (z : ZMod (q ^ k)) = x then (1 : ℝ) else 0 : ℝ) : ℂ) *
            charZMod q k r x =
      ∑ y ∈ Finset.range (2 * N), ∑ z ∈ Finset.range (2 * N),
        charZMod q k r ((y : ZMod (q ^ k)) - (z : ZMod (q ^ k))) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single ((y : ZMod (q ^ k)) - (z : ZMod (q ^ k)))]
    · simp
    · intro x _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hswap1]
  have hsplit : ∑ y ∈ Finset.range (2 * N), ∑ z ∈ Finset.range (2 * N),
        charZMod q k r ((y : ZMod (q ^ k)) - (z : ZMod (q ^ k))) =
      (∑ y ∈ Finset.range (2 * N), charZMod q k r (y : ZMod (q ^ k))) *
      starRingEnd ℂ (∑ z ∈ Finset.range (2 * N), charZMod q k r (z : ZMod (q ^ k))) := by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => charZMod_sub (by omega : 1 ≤ q) r _ _
  rw [hsplit, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Exact Fourier inversion for `fejerW`:
`fejerW q k N x = (1 / q^k) * ∑ r, fejerWHat q k N r * charZMod q k r (-x)`. -/
theorem fejerW_fourier_inversion {q k N : ℕ} [NeZero (q ^ k)] (hq : 2 ≤ q) (x : ZMod (q ^ k)) :
    ((fejerW q k N x : ℝ) : ℂ) =
      (1 / ((q ^ k : ℕ) : ℂ)) *
        ∑ r : ZMod (q ^ k), ((fejerWHat q k N r : ℝ) : ℂ) * charZMod q k r (-x) := by
  have hMpos : 0 < q ^ k := NeZero.pos (q ^ k)
  have hMne : ((q ^ k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hMpos)
  simp_rw [← fejerWHat_eq_fourier_sum hq, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ u : ZMod (q ^ k),
      (∑ r : ZMod (q ^ k),
        ((fejerW q k N u : ℝ) : ℂ) * charZMod q k r u * charZMod q k r (-x)) =
      if u = x then ((fejerW q k N u : ℝ) : ℂ) * ((q ^ k : ℕ) : ℂ) else 0 := by
    intro u
    have hmul : ∀ r : ZMod (q ^ k),
        ((fejerW q k N u : ℝ) : ℂ) * charZMod q k r u * charZMod q k r (-x) =
        ((fejerW q k N u : ℝ) : ℂ) *
          eC (((r.val : ℝ) * ((u - x).val : ℝ)) / ((q ^ k : ℕ) : ℝ)) := by
      intro r
      rw [mul_assoc, ← charZMod_add (by omega : 1 ≤ q), ← sub_eq_add_neg]
      rfl
    simp_rw [hmul, ← Finset.mul_sum, zmod_char_orthogonality (u - x)]
    by_cases hux : u = x
    · subst hux; simp
    · have hne : u - x ≠ 0 := sub_ne_zero.mpr hux
      simp [hux, hne]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ x]
  simp only [Finset.mem_univ, ↓reduceIte]
  field_simp [hMne]

lemma fejerWHat_neg {q k N : ℕ} (hq : 2 ≤ q) (r : ZMod (q ^ k)) :
    fejerWHat q k N (-r) = fejerWHat q k N r := by
  unfold fejerWHat
  have hconj : ∑ y ∈ Finset.range (2 * N), charZMod q k (-r) (y : ZMod (q ^ k)) =
      starRingEnd ℂ (∑ y ∈ Finset.range (2 * N), charZMod q k r (y : ZMod (q ^ k))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [charZMod_comm, charZMod_neg (by omega : 1 ≤ q), charZMod_comm]
  rw [hconj, Complex.norm_conj]

/-- Fourier upper bound on `∑_{w ∈ Σ} fejerW (Ψ_k(w))`. -/
theorem fejerW_sum_le_fourier {p q k N : ℕ} [NeZero (q ^ k)] (hq : 2 ≤ q) :
    ∑ w ∈ SigmaZ p q k, fejerW q k N (psiZMod p q k w) ≤
      (1 / ((q ^ k : ℕ) : ℝ)) *
        ∑ r : ZMod (q ^ k),
          fejerWHat q k N r * ‖∑ w ∈ SigmaZ p q k, charZMod q k r (psiZMod p q k w)‖ := by
  have hC : ((∑ w ∈ SigmaZ p q k, fejerW q k N (psiZMod p q k w) : ℝ) : ℂ) =
      (1 / ((q ^ k : ℕ) : ℂ)) *
        ∑ r : ZMod (q ^ k),
          ((fejerWHat q k N r : ℝ) : ℂ) *
            (∑ w ∈ SigmaZ p q k, charZMod q k r (psiZMod p q k w)) := by
    rw [Complex.ofReal_sum]
    simp_rw [fejerW_fourier_inversion hq, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    -- Reindex r ↦ -r
    have hreindex : ∑ r : ZMod (q ^ k), ∑ w ∈ SigmaZ p q k,
          ((fejerWHat q k N r : ℝ) : ℂ) * charZMod q k r (-psiZMod p q k w) =
        ∑ r : ZMod (q ^ k), ∑ w ∈ SigmaZ p q k,
          ((fejerWHat q k N (-r) : ℝ) : ℂ) * charZMod q k (-r) (-psiZMod p q k w) :=
      (Fintype.sum_equiv (Equiv.neg (ZMod (q ^ k))) _ _ (fun _ => rfl)).symm
    rw [hreindex]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [fejerWHat_neg hq, ← Finset.mul_sum]
    apply congrArg (((fejerWHat q k N r : ℝ) : ℂ) * ·)
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [charZMod_comm, charZMod_neg (by omega : 1 ≤ q), charZMod_comm,
        charZMod_neg (by omega : 1 ≤ q)]
    exact Complex.conj_conj _
  have hnn : 0 ≤ ∑ w ∈ SigmaZ p q k, fejerW q k N (psiZMod p q k w) :=
    Finset.sum_nonneg fun w _ => fejerW_nonneg q k N _
  have hnorm_eq : ‖((∑ w ∈ SigmaZ p q k, fejerW q k N (psiZMod p q k w) : ℝ) : ℂ)‖ =
      ∑ w ∈ SigmaZ p q k, fejerW q k N (psiZMod p q k w) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hnn]
  rw [← hnorm_eq, hC, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖∑ r : ZMod (q ^ k),
          ((fejerWHat q k N r : ℝ) : ℂ) *
            (∑ w ∈ SigmaZ p q k, charZMod q k r (psiZMod p q k w))‖
      ≤ ∑ r : ZMod (q ^ k),
          ‖((fejerWHat q k N r : ℝ) : ℂ) *
            (∑ w ∈ SigmaZ p q k, charZMod q k r (psiZMod p q k w))‖ := norm_sum_le _ _
    _ = ∑ r : ZMod (q ^ k),
          fejerWHat q k N r * ‖∑ w ∈ SigmaZ p q k, charZMod q k r (psiZMod p q k w)‖ := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejerWHat_nonneg q k N r)]

/-- Subgroup `H_v = q^v Z / q^k Z = {r ∈ ZMod (q^k) : q^v ∣ r.val}`. -/
def H_sub (q k v : ℕ) [NeZero (q ^ k)] : Finset (ZMod (q ^ k)) :=
  Finset.univ.filter (fun r => q ^ v ∣ r.val)

/-- **3-Line Subgroup Poisson Summation (Step 6, Prime AND Composite `q`)**:
For `0 ≤ v ≤ k` and `2 * N ≤ q^(k - v)`, `(1 / q^k) ∑_{r ∈ H_v} ŵ(r) = 2 / q^v`. -/
theorem subgroup_poisson_summation {q k N v : ℕ} [NeZero (q ^ k)] (hq : 2 ≤ q) (hN : 1 ≤ N)
    (hvk : v ≤ k) (h2N : 2 * N ≤ q ^ (k - v)) :
    (1 / ((q ^ k : ℕ) : ℝ)) * ∑ r ∈ H_sub q k v, fejerWHat q k N r = 2 / ((q : ℝ) ^ v) := by
  have hkvpos : 0 < q ^ (k - v) := Nat.pow_pos (by omega)
  have hqvpos : 0 < q ^ v := Nat.pow_pos (by omega)
  have : NeZero (q ^ (k - v)) := ⟨ne_of_gt hkvpos⟩
  have hpow_mul : q ^ v * q ^ (k - v) = q ^ k := by
    rw [← pow_add, Nat.add_sub_of_le hvk]
  -- Bijection s : ZMod (q^(k-v)) ↦ (q^v * s.val : ZMod (q^k)) onto H_sub q k v
  let φ : ZMod (q ^ (k - v)) → ZMod (q ^ k) := fun s => ((q ^ v * s.val : ℕ) : ZMod (q ^ k))
  have hφ_val : ∀ s : ZMod (q ^ (k - v)), (φ s).val = q ^ v * s.val := by
    intro s
    have hlt : q ^ v * s.val < q ^ k := by
      rw [← hpow_mul]
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt s) hqvpos
    exact ZMod.val_natCast_of_lt hlt
  have hsum_bij : ∑ r ∈ H_sub q k v, ((fejerWHat q k N r : ℝ) : ℂ) =
      ∑ s : ZMod (q ^ (k - v)), ((fejerWHat q k N (φ s) : ℝ) : ℂ) := by
    symm
    refine Finset.sum_bij (fun s _ => φ s) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro s _
      simp only [H_sub, Finset.mem_filter, Finset.mem_univ, true_and, hφ_val]
      exact dvd_mul_right _ _
    · intro s₁ _ s₂ _ heq
      have hv := congrArg ZMod.val heq
      rw [hφ_val, hφ_val] at hv
      have hs : s₁.val = s₂.val := Nat.eq_of_mul_eq_mul_left hqvpos hv
      exact (ZMod.val_injective (q ^ (k - v))) hs
    · intro r hr
      simp only [H_sub, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      obtain ⟨m, hm⟩ := hr
      have hmlt : m < q ^ (k - v) := by
        have hlt : r.val < q ^ k := ZMod.val_lt r
        rw [hm, ← hpow_mul] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      refine ⟨(m : ZMod (q ^ (k - v))), Finset.mem_univ _, ?_⟩
      apply (ZMod.val_injective (q ^ k))
      rw [hφ_val, ZMod.val_natCast_of_lt hmlt, ← hm]
  -- Compute in ℂ, then take real parts
  have hC : (1 / ((q ^ k : ℕ) : ℂ)) * ∑ r ∈ H_sub q k v, ((fejerWHat q k N r : ℝ) : ℂ) =
      ((2 / ((q : ℝ) ^ v) : ℝ) : ℂ) := by
    rw [hsum_bij]
    simp_rw [← fejerWHat_eq_fourier_sum hq]
    rw [Finset.sum_comm]
    have hinner : ∀ x : ZMod (q ^ k),
        (∑ s : ZMod (q ^ (k - v)), ((fejerW q k N x : ℝ) : ℂ) * charZMod q k (φ s) x) =
        if x = 0 then ((fejerW q k N 0 : ℝ) : ℂ) * ((q ^ (k - v) : ℕ) : ℂ) else 0 := by
      intro x
      rw [← Finset.mul_sum]
      have hchar_eq : ∀ s : ZMod (q ^ (k - v)),
          charZMod q k (φ s) x =
          eC (((s.val : ℝ) * (((x.val : ZMod (q ^ (k - v))).val : ℝ))) / ((q ^ (k - v) : ℕ) : ℝ)) := by
        intro s
        unfold charZMod
        rw [hφ_val]
        have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
        have h1 : (((q ^ v * s.val : ℕ) : ℝ) * (x.val : ℝ)) / ((q ^ k : ℕ) : ℝ) =
            ((s.val : ℝ) * (x.val : ℝ)) / ((q ^ (k - v) : ℕ) : ℝ) := by
          have hpmR : ((q ^ k : ℕ) : ℝ) = ((q ^ v : ℕ) : ℝ) * ((q ^ (k - v) : ℕ) : ℝ) := by
            exact_mod_cast hpow_mul.symm
          rw [hpmR, Nat.cast_mul]
          have hne1 : ((q ^ v : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hqvpos)
          have hne2 : ((q ^ (k - v) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hkvpos)
          field_simp [hne1, hne2]
        rw [h1, ZMod.val_natCast]
        have hdiv := Nat.div_add_mod x.val (q ^ (k - v))
        set m : ℕ := x.val / (q ^ (k - v))
        have hne2 : ((q ^ (k - v) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hkvpos)
        have h2 : ((s.val : ℝ) * (x.val : ℝ)) / ((q ^ (k - v) : ℕ) : ℝ) =
            ((s.val : ℝ) * ((x.val % q ^ (k - v) : ℕ) : ℝ)) / ((q ^ (k - v) : ℕ) : ℝ) +
              (((s.val * m : ℕ) : ℤ) : ℝ) := by
          have hdivR : ((q : ℝ) ^ (k - v)) * (m : ℝ) + ((x.val % q ^ (k - v) : ℕ) : ℝ) = (x.val : ℝ) := by
            exact_mod_cast hdiv
          push_cast
          field_simp [show (q : ℝ) ^ (k - v) ≠ 0 by positivity]
          nlinarith
        rw [h2, eC_add_int]
      simp_rw [hchar_eq]
      rw [zmod_char_orthogonality (x.val : ZMod (q ^ (k - v)))]
      by_cases hx0 : x = 0
      · subst hx0; simp
      · simp only [hx0, ↓reduceIte]
        by_cases hdvd : (x.val : ZMod (q ^ (k - v))) = 0
        · have hdvd' : q ^ (k - v) ∣ x.val := (ZMod.natCast_eq_zero_iff _ _).mp hdvd
          have hwx0 : fejerW q k N x = 0 := by
            by_contra hne
            exact hx0 (fejerW_eq_zero_of_dvd hq hvk h2N hdvd' hne)
          simp [hwx0]
        · simp only [hdvd, ↓reduceIte, mul_zero]
    simp_rw [hinner]
    rw [Finset.sum_ite_eq' Finset.univ (0 : ZMod (q ^ k))]
    simp only [Finset.mem_univ, ↓reduceIte]
    have h2N_k : 2 * N ≤ q ^ k := le_trans h2N (Nat.pow_le_pow_right (by omega) (by omega))
    rw [fejerW_zero hN h2N_k]
    have hpmC : ((q ^ k : ℕ) : ℂ) = ((q : ℂ) ^ v) * ((q ^ (k - v) : ℕ) : ℂ) := by
      have : q ^ k = q ^ v * q ^ (k - v) := hpow_mul.symm
      rw [this, Nat.cast_mul, Nat.cast_pow]
    rw [hpmC]
    have hne1 : (q : ℂ) ^ v ≠ 0 := pow_ne_zero v (Nat.cast_ne_zero.mpr (by omega))
    have hne2 : (q : ℂ) ^ (k - v) ≠ 0 := pow_ne_zero (k - v) (Nat.cast_ne_zero.mpr (by omega))
    push_cast
    field_simp [hne1, hne2]
  apply Complex.ofReal_injective
  push_cast at hC ⊢
  exact hC

/-- Explicit convergent geometric shell-sum constant (independent of `V_0` and `k`). -/
noncomputable def shellConst (_q : ℕ) (C0 c2 : ℝ) : ℝ :=
  4 * (c2 / Real.log (3 / 2 : ℝ)) ^ c2 * Real.exp (Real.log (3 / 2 : ℝ) * C0)

lemma shellConst_pos {q : ℕ} {C0 c2 : ℝ} (hc2 : 0 < c2) : 0 < shellConst q C0 c2 := by
  have hlog : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  unfold shellConst
  positivity

/-- Convergent geometric shell sum: `∑_{v < V0} (v + C0)^c2 / q^v ≤ shellConst q C0 c2`. -/
theorem shell_sum_bound {q : ℕ} (hq : 2 ≤ q) {C0 c2 : ℝ} (hC0 : 0 < C0) (hc2 : 0 < c2)
    (V0 : ℕ) :
    ∑ v ∈ Finset.range V0, ((v : ℝ) + C0) ^ c2 / ((q : ℝ) ^ v) ≤ shellConst q C0 c2 := by
  set ε : ℝ := Real.log (3 / 2 : ℝ)
  have hε : 0 < ε := Real.log_pos (by norm_num)
  have hexp_ε : Real.exp ε = 3 / 2 := Real.exp_log (by norm_num)
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  -- Pointwise bound: (v + C0)^c2 ≤ (c2 / ε)^c2 * exp(ε * C0) * (3/2)^v
  have hterm : ∀ v : ℕ,
      ((v : ℝ) + C0) ^ c2 / ((q : ℝ) ^ v) ≤
        ((c2 / ε) ^ c2 * Real.exp (ε * C0)) * (3 / 4 : ℝ) ^ v := by
    intro v
    have hx_pos : 0 < (v : ℝ) + C0 := by positivity
    have hy_le : ε * ((v : ℝ) + C0) / c2 ≤ Real.exp (ε * ((v : ℝ) + C0) / c2) := by
      linarith [Real.add_one_le_exp (ε * ((v : ℝ) + C0) / c2)]
    have hrpow : (ε * ((v : ℝ) + C0) / c2) ^ c2 ≤ Real.exp (ε * ((v : ℝ) + C0)) := by
      have h1 := Real.rpow_le_rpow (by positivity) hy_le hc2.le
      rw [← Real.exp_mul, div_mul_cancel₀ _ (ne_of_gt hc2)] at h1
      exact h1
    have hsplit_pow : (ε * ((v : ℝ) + C0) / c2) ^ c2 =
        (ε / c2) ^ c2 * ((v : ℝ) + C0) ^ c2 := by
      rw [show ε * ((v : ℝ) + C0) / c2 = (ε / c2) * ((v : ℝ) + C0) by ring,
          Real.mul_rpow (by positivity) hx_pos.le]
    have hinv_pow : (ε / c2) ^ c2 * (c2 / ε) ^ c2 = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      have : (ε / c2) * (c2 / ε) = 1 := by field_simp [ne_of_gt hε, ne_of_gt hc2]
      rw [this, Real.one_rpow]
    have hnum_le : ((v : ℝ) + C0) ^ c2 ≤ (c2 / ε) ^ c2 * Real.exp (ε * ((v : ℝ) + C0)) := by
      have h1 := mul_le_mul_of_nonneg_left hrpow (by positivity : 0 ≤ (c2 / ε) ^ c2)
      rw [hsplit_pow, ← mul_assoc, mul_comm ((c2 / ε) ^ c2), hinv_pow, one_mul] at h1
      exact h1
    have hexp_split : Real.exp (ε * ((v : ℝ) + C0)) = Real.exp (ε * C0) * (3 / 2 : ℝ) ^ v := by
      rw [mul_add, Real.exp_add, mul_comm (Real.exp (ε * (v : ℝ)))]
      congr 1
      rw [mul_comm ε (v : ℝ), Real.exp_nat_mul, hexp_ε]
    have hratio : (3 / 2 : ℝ) ^ v / (q : ℝ) ^ v ≤ (3 / 4 : ℝ) ^ v := by
      rw [← div_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ v
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hqpow_pos : (0 : ℝ) < (q : ℝ) ^ v := by
      have hqpos : (0 : ℝ) < (q : ℝ) := cast_q_pos hq
      positivity
    calc ((v : ℝ) + C0) ^ c2 / ((q : ℝ) ^ v)
        ≤ ((c2 / ε) ^ c2 * Real.exp (ε * ((v : ℝ) + C0))) / ((q : ℝ) ^ v) :=
          div_le_div_of_nonneg_right hnum_le hqpow_pos.le
      _ = ((c2 / ε) ^ c2 * Real.exp (ε * C0)) * ((3 / 2 : ℝ) ^ v / (q : ℝ) ^ v) := by
          rw [hexp_split]; ring
      _ ≤ ((c2 / ε) ^ c2 * Real.exp (ε * C0)) * (3 / 4 : ℝ) ^ v :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
  have hgeom : ∑ v ∈ Finset.range V0, (3 / 4 : ℝ) ^ v ≤ 4 := by
    rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
    have hnn : 0 ≤ (3 / 4 : ℝ) ^ V0 := by positivity
    have hrew : ((3 / 4 : ℝ) ^ V0 - 1) / (3 / 4 - 1) = 4 - 4 * (3 / 4 : ℝ) ^ V0 := by ring
    linarith
  calc ∑ v ∈ Finset.range V0, ((v : ℝ) + C0) ^ c2 / ((q : ℝ) ^ v)
      ≤ ∑ v ∈ Finset.range V0, ((c2 / ε) ^ c2 * Real.exp (ε * C0)) * (3 / 4 : ℝ) ^ v :=
        Finset.sum_le_sum fun v _ => hterm v
    _ = ((c2 / ε) ^ c2 * Real.exp (ε * C0)) * ∑ v ∈ Finset.range V0, (3 / 4 : ℝ) ^ v :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((c2 / ε) ^ c2 * Real.exp (ε * C0)) * 4 :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = shellConst q C0 c2 := by unfold shellConst; simp only [ε]; ring

/-- **Combined Step 6 Subgroup Poisson Counting Bound**:
Given uniform pointwise Fourier decay `‖muHat p q k r‖ ≤ C2 * ((vq q k r + C0) / k) ^ c2`,
for any `k ≥ 1`, `N ≥ 1`, `V0 < k` with `2 * N ≤ q ^ (k - V0)`,
`∑_{w ∈ Σ} fejerW (Ψ_k(w)) ≤ |Σ| * (2 / q^V0 + 2 * C2 * shellConst q C0 c2 / k^c2)`. -/
theorem poisson_counting_bound {p q k N V0 : ℕ} {C0 C2 c2 : ℝ}
    (hq : 2 ≤ q) (hN : 1 ≤ N) (hk : 1 ≤ k) (hV0k : V0 ≤ k) (h2N : 2 * N ≤ q ^ (k - V0))
    (hC0 : 0 < C0) (hC2 : 0 ≤ C2) (hc2 : 0 < c2)
    (hdecay : ∀ r : ZMod (q ^ k), r ≠ 0 →
      ‖muHat p q k r‖ ≤ C2 * (((vq q k r : ℝ) + C0) / (k : ℝ)) ^ c2) :
    ∑ w ∈ SigmaZ p q k, fejerW q k N (psiZMod p q k w) ≤
      ((SigmaZ p q k).card : ℝ) *
        (2 / ((q : ℝ) ^ V0) + (2 * C2 * shellConst q C0 c2) / ((k : ℝ) ^ c2)) := by
  have hMpos : 0 < q ^ k := Nat.pow_pos (by omega)
  have : NeZero (q ^ k) := ⟨ne_of_gt hMpos⟩
  have hcard_nn : (0 : ℝ) ≤ ((SigmaZ p q k).card : ℝ) := Nat.cast_nonneg _
  have hMposR : (0 : ℝ) < ((q ^ k : ℕ) : ℝ) := Nat.cast_pos.mpr hMpos
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  -- Express exponential sum norm in terms of |Σ| * ‖muHat‖
  have hnorm_sum : ∀ r : ZMod (q ^ k),
      ‖∑ w ∈ SigmaZ p q k, charZMod q k r (psiZMod p q k w)‖ ≤
        ((SigmaZ p q k).card : ℝ) *
          (if r ∈ H_sub q k V0 then 1 else C2 * (((vq q k r : ℝ) + C0) / (k : ℝ)) ^ c2) := by
    intro r
    by_cases hH : r ∈ H_sub q k V0
    · simp only [hH, ↓reduceIte, mul_one]
      calc ‖∑ w ∈ SigmaZ p q k, charZMod q k r (psiZMod p q k w)‖
          ≤ ∑ w ∈ SigmaZ p q k, ‖charZMod q k r (psiZMod p q k w)‖ := norm_sum_le _ _
        _ = ((SigmaZ p q k).card : ℝ) := by simp [charZMod_norm]
    · simp only [hH, ↓reduceIte]
      have hr_ne : r ≠ 0 := by
        intro h0
        apply hH
        simp [H_sub, h0]
      rcases Nat.eq_zero_or_pos (SigmaZ p q k).card with h0 | hpos
      · have hemp : SigmaZ p q k = ∅ := Finset.card_eq_zero.mp h0
        simp [hemp]
      · have hmu := hdecay r hr_ne
        unfold muHat at hmu
        rw [norm_div, Complex.norm_natCast, div_le_iff₀ (Nat.cast_pos.mpr hpos)] at hmu
        linarith
  -- Bound the full Fourier sum by splitting ZMod (q^k) into H_{V0} and shells v < V0
  have hsplit_sum :
      (1 / ((q ^ k : ℕ) : ℝ)) *
        ∑ r : ZMod (q ^ k),
          fejerWHat q k N r * ‖∑ w ∈ SigmaZ p q k, charZMod q k r (psiZMod p q k w)‖ ≤
      ((SigmaZ p q k).card : ℝ) *
        ((1 / ((q ^ k : ℕ) : ℝ)) * ∑ r ∈ H_sub q k V0, fejerWHat q k N r +
         ∑ v ∈ Finset.range V0,
           (C2 * (((v : ℝ) + C0) / (k : ℝ)) ^ c2) *
             ((1 / ((q ^ k : ℕ) : ℝ)) * ∑ r ∈ H_sub q k v, fejerWHat q k N r)) := by
    have hstep1 :
        ∑ r : ZMod (q ^ k),
          fejerWHat q k N r * ‖∑ w ∈ SigmaZ p q k, charZMod q k r (psiZMod p q k w)‖ ≤
        ((SigmaZ p q k).card : ℝ) *
          (∑ r ∈ H_sub q k V0, fejerWHat q k N r +
           ∑ r ∈ Finset.univ.filter (fun r : ZMod (q ^ k) => r ∉ H_sub q k V0),
             fejerWHat q k N r * (C2 * (((vq q k r : ℝ) + C0) / (k : ℝ)) ^ c2)) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun r : ZMod (q ^ k) => r ∈ H_sub q k V0)
        (fun r => fejerWHat q k N r *
          ‖∑ w ∈ SigmaZ p q k, charZMod q k r (psiZMod p q k w)‖)).symm
      rw [hpart, mul_add]
      apply add_le_add
      · have hfilt : Finset.univ.filter (fun r : ZMod (q ^ k) => r ∈ H_sub q k V0) = H_sub q k V0 := by
          ext r; simp
        rw [hfilt, Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr => ?_
        have h := hnorm_sum r
        simp only [hr, ↓reduceIte, mul_one] at h
        have h1 := mul_le_mul_of_nonneg_left h (fejerWHat_nonneg q k N r)
        linarith
      · rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr => ?_
        have hnotH : r ∉ H_sub q k V0 := (Finset.mem_filter.mp hr).2
        have h := hnorm_sum r
        simp only [hnotH, ↓reduceIte] at h
        have h1 := mul_le_mul_of_nonneg_left h (fejerWHat_nonneg q k N r)
        linarith
    -- Every r ∉ H_{V0} has r ≠ 0 and vq q k r < V0, hence belongs to H_{vq q k r}
    have hshells :
        ∑ r ∈ Finset.univ.filter (fun r : ZMod (q ^ k) => r ∉ H_sub q k V0),
          fejerWHat q k N r * (C2 * (((vq q k r : ℝ) + C0) / (k : ℝ)) ^ c2) ≤
        ∑ v ∈ Finset.range V0,
          (C2 * (((v : ℝ) + C0) / (k : ℝ)) ^ c2) * ∑ r ∈ H_sub q k v, fejerWHat q k N r := by
      -- Group by v = vq q k r ∈ range V0
      have hmaps : ∀ r ∈ Finset.univ.filter (fun r : ZMod (q ^ k) => r ∉ H_sub q k V0),
          vq q k r ∈ Finset.range V0 := by
        intro r hr
        have hnotH : r ∉ H_sub q k V0 := (Finset.mem_filter.mp hr).2
        have hr_ne : r ≠ 0 := fun h0 => hnotH (by simp [H_sub, h0])
        rw [Finset.mem_range]
        by_contra hge
        have hV0_le : V0 ≤ vq q k r := not_lt.mp hge
        have hdvd := dvd_trans (Nat.pow_dvd_pow q hV0_le) (vq_spec hq hk hr_ne).2.1
        exact hnotH (by simp [H_sub, hdvd])
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [Finset.mul_sum]
      have hsub : (Finset.univ.filter (fun r : ZMod (q ^ k) => r ∉ H_sub q k V0)).filter
          (fun r => vq q k r = v) ⊆ H_sub q k v := by
        intro r hr
        have hr1 := Finset.mem_filter.mp hr
        have hnotH : r ∉ H_sub q k V0 := (Finset.mem_filter.mp hr1.1).2
        have hr_ne : r ≠ 0 := fun h0 => hnotH (by simp [H_sub, h0])
        have hv_eq : vq q k r = v := hr1.2
        simp only [H_sub, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hv_eq]
        exact (vq_spec hq hk hr_ne).2.1
      calc ∑ r ∈ (Finset.univ.filter (fun r : ZMod (q ^ k) => r ∉ H_sub q k V0)).filter
              (fun r => vq q k r = v),
            fejerWHat q k N r * (C2 * (((vq q k r : ℝ) + C0) / (k : ℝ)) ^ c2)
          = ∑ r ∈ (Finset.univ.filter (fun r : ZMod (q ^ k) => r ∉ H_sub q k V0)).filter
              (fun r => vq q k r = v),
            (C2 * (((v : ℝ) + C0) / (k : ℝ)) ^ c2) * fejerWHat q k N r := by
            refine Finset.sum_congr rfl fun r hr => ?_
            rw [(Finset.mem_filter.mp hr).2]; ring
        _ ≤ ∑ r ∈ H_sub q k v, (C2 * (((v : ℝ) + C0) / (k : ℝ)) ^ c2) * fejerWHat q k N r := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => ?_
            exact mul_nonneg (mul_nonneg hC2 (Real.rpow_nonneg (by positivity) _))
              (fejerWHat_nonneg q k N r)
    calc (1 / ((q ^ k : ℕ) : ℝ)) *
          ∑ r : ZMod (q ^ k),
            fejerWHat q k N r * ‖∑ w ∈ SigmaZ p q k, charZMod q k r (psiZMod p q k w)‖
        ≤ (1 / ((q ^ k : ℕ) : ℝ)) *
          (((SigmaZ p q k).card : ℝ) *
            (∑ r ∈ H_sub q k V0, fejerWHat q k N r +
             ∑ v ∈ Finset.range V0,
               (C2 * (((v : ℝ) + C0) / (k : ℝ)) ^ c2) * ∑ r ∈ H_sub q k v, fejerWHat q k N r)) := by
          refine mul_le_mul_of_nonneg_left (le_trans hstep1 (mul_le_mul_of_nonneg_left
            (add_le_add le_rfl hshells) hcard_nn)) (by positivity)
      _ = ((SigmaZ p q k).card : ℝ) *
          ((1 / ((q ^ k : ℕ) : ℝ)) * ∑ r ∈ H_sub q k V0, fejerWHat q k N r +
           ∑ v ∈ Finset.range V0,
             (C2 * (((v : ℝ) + C0) / (k : ℝ)) ^ c2) *
               ((1 / ((q ^ k : ℕ) : ℝ)) * ∑ r ∈ H_sub q k v, fejerWHat q k N r)) := by
          rw [← mul_assoc, mul_comm (1 / ((q ^ k : ℕ) : ℝ)) ((SigmaZ p q k).card : ℝ), mul_assoc]
          congr 1
          rw [mul_add]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by ring
  -- Evaluate each subgroup sum exactly via subgroup_poisson_summation!
  have hpois_V0 := subgroup_poisson_summation hq hN hV0k h2N
  have hpois_v : ∀ v ∈ Finset.range V0,
      (1 / ((q ^ k : ℕ) : ℝ)) * ∑ r ∈ H_sub q k v, fejerWHat q k N r = 2 / ((q : ℝ) ^ v) := by
    intro v hv
    have hvlt : v < V0 := Finset.mem_range.mp hv
    have h2Nv : 2 * N ≤ q ^ (k - v) :=
      le_trans h2N (Nat.pow_le_pow_right (by omega) (by omega))
    exact subgroup_poisson_summation hq hN (by omega) h2Nv
  have hshell_le :
      ∑ v ∈ Finset.range V0,
        (C2 * (((v : ℝ) + C0) / (k : ℝ)) ^ c2) * (2 / ((q : ℝ) ^ v)) ≤
      (2 * C2 * shellConst q C0 c2) / ((k : ℝ) ^ c2) := by
    have hrew : ∑ v ∈ Finset.range V0,
          (C2 * (((v : ℝ) + C0) / (k : ℝ)) ^ c2) * (2 / ((q : ℝ) ^ v)) =
        ((2 * C2) / ((k : ℝ) ^ c2)) *
          ∑ v ∈ Finset.range V0, ((v : ℝ) + C0) ^ c2 / ((q : ℝ) ^ v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Real.div_rpow (by positivity) hk_pos.le]
      ring
    rw [hrew]
    have hsb := shell_sum_bound hq hC0 hc2 V0
    have h1 := mul_le_mul_of_nonneg_left hsb (by positivity : 0 ≤ (2 * C2) / ((k : ℝ) ^ c2))
    linarith [show ((2 * C2) / ((k : ℝ) ^ c2)) * shellConst q C0 c2 =
        (2 * C2 * shellConst q C0 c2) / ((k : ℝ) ^ c2) by ring]
  calc ∑ w ∈ SigmaZ p q k, fejerW q k N (psiZMod p q k w)
      ≤ (1 / ((q ^ k : ℕ) : ℝ)) *
          ∑ r : ZMod (q ^ k),
            fejerWHat q k N r * ‖∑ w ∈ SigmaZ p q k, charZMod q k r (psiZMod p q k w)‖ :=
        fejerW_sum_le_fourier hq
    _ ≤ ((SigmaZ p q k).card : ℝ) *
          ((1 / ((q ^ k : ℕ) : ℝ)) * ∑ r ∈ H_sub q k V0, fejerWHat q k N r +
           ∑ v ∈ Finset.range V0,
             (C2 * (((v : ℝ) + C0) / (k : ℝ)) ^ c2) *
               ((1 / ((q ^ k : ℕ) : ℝ)) * ∑ r ∈ H_sub q k v, fejerWHat q k N r)) := hsplit_sum
    _ = ((SigmaZ p q k).card : ℝ) *
          (2 / ((q : ℝ) ^ V0) +
           ∑ v ∈ Finset.range V0,
             (C2 * (((v : ℝ) + C0) / (k : ℝ)) ^ c2) * (2 / ((q : ℝ) ^ v))) := by
        rw [hpois_V0]
        congr 2
        exact Finset.sum_congr rfl fun v hv => by rw [hpois_v v hv]
    _ ≤ ((SigmaZ p q k).card : ℝ) *
          (2 / ((q : ℝ) ^ V0) + (2 * C2 * shellConst q C0 c2) / ((k : ℝ) ^ c2)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hshell_le) hcard_nn

end PaperI
end AdelicTransferMathlib
