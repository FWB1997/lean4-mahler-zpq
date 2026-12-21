/-!
# Exact Ordered-Field Rationals (`QRat`) in Pure Lean 4 Core

Unnormalized exact rational numbers `(num : Int, den : Nat, den_pos : 0 < den)` with
cleared-denominator semantic equality `eqv` (`≈`), total order `≤` / `<`, exact ring
operations, total inverse/division, integer powers, and absolute value.
Zero external dependencies (pure `Init` only).
-/

namespace AdelicTransfer

structure QRat where
  num : Int
  den : Nat
  den_pos : 0 < den
deriving Repr

namespace QRat

def ofInt (z : Int) : QRat := ⟨z, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : QRat := ⟨(n : Int), 1, Nat.zero_lt_one⟩
def mk' (num : Int) (den : Nat) (h : 0 < den := by omega) : QRat := ⟨num, den, h⟩

def zero : QRat := ofNat 0
def one : QRat := ofNat 1

instance (n : Nat) : OfNat QRat n where
  ofNat := ofNat n

def neg (x : QRat) : QRat :=
  ⟨-x.num, x.den, x.den_pos⟩

def add (x y : QRat) : QRat :=
  ⟨x.num * (y.den : Int) + y.num * (x.den : Int), x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def sub (x y : QRat) : QRat :=
  ⟨x.num * (y.den : Int) - y.num * (x.den : Int), x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def mul (x y : QRat) : QRat :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def inv (x : QRat) : QRat :=
  if h : 0 < x.num then
    ⟨(x.den : Int), x.num.natAbs, by omega⟩
  else if h' : x.num < 0 then
    ⟨-(x.den : Int), x.num.natAbs, by omega⟩
  else
    ⟨0, 1, Nat.zero_lt_one⟩

def div (x y : QRat) : QRat :=
  mul x (inv y)

def abs (x : QRat) : QRat :=
  ⟨(x.num.natAbs : Int), x.den, x.den_pos⟩

def pow (x : QRat) (n : Nat) : QRat :=
  ⟨x.num ^ n, x.den ^ n, Nat.pow_pos x.den_pos⟩

def eqv (x y : QRat) : Prop :=
  x.num * (y.den : Int) = y.num * (x.den : Int)

def le (x y : QRat) : Prop :=
  x.num * (y.den : Int) ≤ y.num * (x.den : Int)

def lt (x y : QRat) : Prop :=
  x.num * (y.den : Int) < y.num * (x.den : Int)

instance : Neg QRat := ⟨neg⟩
instance : Add QRat := ⟨add⟩
instance : Sub QRat := ⟨sub⟩
instance : Mul QRat := ⟨mul⟩
instance : Div QRat := ⟨div⟩
instance : HPow QRat Nat QRat := ⟨pow⟩
instance : LE QRat := ⟨le⟩
instance : LT QRat := ⟨lt⟩

instance : DecidableRel eqv := fun x y => inferInstanceAs (Decidable (x.num * (y.den : Int) = y.num * (x.den : Int)))
instance : DecidableRel (· ≤ · : QRat → QRat → Prop) := fun x y => inferInstanceAs (Decidable (x.num * (y.den : Int) ≤ y.num * (x.den : Int)))
instance : DecidableRel (· < · : QRat → QRat → Prop) := fun x y => inferInstanceAs (Decidable (x.num * (y.den : Int) < y.num * (x.den : Int)))

def max (x y : QRat) : QRat := if x ≤ y then y else x
def min (x y : QRat) : QRat := if x ≤ y then x else y

scoped infix:50 " ≈ " => QRat.eqv

theorem den_int_pos (x : QRat) : (0 : Int) < (x.den : Int) := by
  exact Int.natCast_pos.mpr x.den_pos

theorem den_int_ne_zero (x : QRat) : (x.den : Int) ≠ 0 := by
  have := den_int_pos x; omega

/-! ### Helper Int arithmetic lemmas -/

theorem int_mul_cancel_pos {a b c : Int} (hc : 0 < c) (h : a * c = b * c) : a = b := by
  have h0 : (a - b) * c = 0 := by
    rw [Int.sub_mul, h, Int.sub_self]
  rcases Int.mul_eq_zero.mp h0 with hab | hc0
  · omega
  · omega

theorem int_le_of_mul_le_mul_right {a b c : Int} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  if hab : a ≤ b then
    exact hab
  else
    have h1 : 0 < (a - b) * c := Int.mul_pos (by omega) hc
    rw [Int.sub_mul] at h1
    omega

theorem int_lt_of_mul_lt_mul_right {a b c : Int} (hc : 0 < c) (h : a * c < b * c) : a < b := by
  if hab : a < b then
    exact hab
  else
    have h1 : 0 ≤ (a - b) * c := Int.mul_nonneg (by omega) (by omega)
    rw [Int.sub_mul] at h1
    omega

/-! ### Equivalence relation properties -/

theorem eqv_refl (x : QRat) : x ≈ x := rfl

theorem eqv_symm {x y : QRat} (h : x ≈ y) : y ≈ x := h.symm

theorem eqv_trans {x y z : QRat} (hxy : x ≈ y) (hyz : y ≈ z) : x ≈ z := by
  unfold eqv at hxy hyz ⊢
  apply int_mul_cancel_pos (den_int_pos y)
  calc
    x.num * (z.den : Int) * (y.den : Int)
        = (x.num * (y.den : Int)) * (z.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (z.den : Int), ← Int.mul_assoc]
    _ = (y.num * (x.den : Int)) * (z.den : Int) := by rw [hxy]
    _ = (y.num * (z.den : Int)) * (x.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (x.den : Int), ← Int.mul_assoc]
    _ = (z.num * (y.den : Int)) * (x.den : Int) := by rw [hyz]
    _ = z.num * (x.den : Int) * (y.den : Int) := by rw [Int.mul_assoc, Int.mul_comm (y.den : Int), ← Int.mul_assoc]

/-! ### Order properties -/

theorem le_refl (x : QRat) : x ≤ x := Int.le_refl _

theorem le_trans {x y z : QRat} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  change x.num * (y.den : Int) ≤ y.num * (x.den : Int) at hxy
  change y.num * (z.den : Int) ≤ z.num * (y.den : Int) at hyz
  change x.num * (z.den : Int) ≤ z.num * (x.den : Int)
  apply int_le_of_mul_le_mul_right (den_int_pos y)
  have h1 : (x.num * (y.den : Int)) * (z.den : Int) ≤ (y.num * (x.den : Int)) * (z.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hxy (Int.le_of_lt (den_int_pos z))
  have h2 : (y.num * (z.den : Int)) * (x.den : Int) ≤ (z.num * (y.den : Int)) * (x.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hyz (Int.le_of_lt (den_int_pos x))
  have e1 : x.num * (z.den : Int) * (y.den : Int) = (x.num * (y.den : Int)) * (z.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (z.den : Int), ← Int.mul_assoc]
  have e2 : (y.num * (x.den : Int)) * (z.den : Int) = (y.num * (z.den : Int)) * (x.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (x.den : Int), ← Int.mul_assoc]
  have e3 : (z.num * (y.den : Int)) * (x.den : Int) = z.num * (x.den : Int) * (y.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (y.den : Int), ← Int.mul_assoc]
  omega

theorem lt_trans {x y z : QRat} (hxy : x < y) (hyz : y < z) : x < z := by
  change x.num * (y.den : Int) < y.num * (x.den : Int) at hxy
  change y.num * (z.den : Int) < z.num * (y.den : Int) at hyz
  change x.num * (z.den : Int) < z.num * (x.den : Int)
  apply int_lt_of_mul_lt_mul_right (den_int_pos y)
  have h1 : (x.num * (y.den : Int)) * (z.den : Int) < (y.num * (x.den : Int)) * (z.den : Int) :=
    Int.mul_lt_mul_of_pos_right hxy (den_int_pos z)
  have h2 : (y.num * (z.den : Int)) * (x.den : Int) < (z.num * (y.den : Int)) * (x.den : Int) :=
    Int.mul_lt_mul_of_pos_right hyz (den_int_pos x)
  have e1 : x.num * (z.den : Int) * (y.den : Int) = (x.num * (y.den : Int)) * (z.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (z.den : Int), ← Int.mul_assoc]
  have e2 : (y.num * (x.den : Int)) * (z.den : Int) = (y.num * (z.den : Int)) * (x.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (x.den : Int), ← Int.mul_assoc]
  have e3 : (z.num * (y.den : Int)) * (x.den : Int) = z.num * (x.den : Int) * (y.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (y.den : Int), ← Int.mul_assoc]
  omega

theorem le_of_lt {x y : QRat} (h : x < y) : x ≤ y := Int.le_of_lt h

theorem le_of_eqv {x y : QRat} (h : x ≈ y) : x ≤ y := Int.le_of_eq h

theorem eqv_of_le_of_le {x y : QRat} (h1 : x ≤ y) (h2 : y ≤ x) : x ≈ y := by
  change x.num * (y.den : Int) ≤ y.num * (x.den : Int) at h1
  change y.num * (x.den : Int) ≤ x.num * (y.den : Int) at h2
  change x.num * (y.den : Int) = y.num * (x.den : Int)
  omega

theorem lt_of_le_of_lt {x y z : QRat} (hxy : x ≤ y) (hyz : y < z) : x < z := by
  change x.num * (y.den : Int) ≤ y.num * (x.den : Int) at hxy
  change y.num * (z.den : Int) < z.num * (y.den : Int) at hyz
  change x.num * (z.den : Int) < z.num * (x.den : Int)
  apply int_lt_of_mul_lt_mul_right (den_int_pos y)
  have h1 : (x.num * (y.den : Int)) * (z.den : Int) ≤ (y.num * (x.den : Int)) * (z.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hxy (Int.le_of_lt (den_int_pos z))
  have h2 : (y.num * (z.den : Int)) * (x.den : Int) < (z.num * (y.den : Int)) * (x.den : Int) :=
    Int.mul_lt_mul_of_pos_right hyz (den_int_pos x)
  have e1 : x.num * (z.den : Int) * (y.den : Int) = (x.num * (y.den : Int)) * (z.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (z.den : Int), ← Int.mul_assoc]
  have e2 : (y.num * (x.den : Int)) * (z.den : Int) = (y.num * (z.den : Int)) * (x.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (x.den : Int), ← Int.mul_assoc]
  have e3 : (z.num * (y.den : Int)) * (x.den : Int) = z.num * (x.den : Int) * (y.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (y.den : Int), ← Int.mul_assoc]
  omega

theorem lt_of_lt_of_le {x y z : QRat} (hxy : x < y) (hyz : y ≤ z) : x < z := by
  change x.num * (y.den : Int) < y.num * (x.den : Int) at hxy
  change y.num * (z.den : Int) ≤ z.num * (y.den : Int) at hyz
  change x.num * (z.den : Int) < z.num * (x.den : Int)
  apply int_lt_of_mul_lt_mul_right (den_int_pos y)
  have h1 : (x.num * (y.den : Int)) * (z.den : Int) < (y.num * (x.den : Int)) * (z.den : Int) :=
    Int.mul_lt_mul_of_pos_right hxy (den_int_pos z)
  have h2 : (y.num * (z.den : Int)) * (x.den : Int) ≤ (z.num * (y.den : Int)) * (x.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hyz (Int.le_of_lt (den_int_pos x))
  have e1 : x.num * (z.den : Int) * (y.den : Int) = (x.num * (y.den : Int)) * (z.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (z.den : Int), ← Int.mul_assoc]
  have e2 : (y.num * (x.den : Int)) * (z.den : Int) = (y.num * (z.den : Int)) * (x.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (x.den : Int), ← Int.mul_assoc]
  have e3 : (z.num * (y.den : Int)) * (x.den : Int) = z.num * (x.den : Int) * (y.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (y.den : Int), ← Int.mul_assoc]
  omega

theorem le_total (x y : QRat) : x ≤ y ∨ y ≤ x := by
  change x.num * (y.den : Int) ≤ y.num * (x.den : Int) ∨ y.num * (x.den : Int) ≤ x.num * (y.den : Int)
  omega

theorem le_of_not_lt {x y : QRat} (h : ¬ y < x) : x ≤ y := by
  change ¬ (y.num * (x.den : Int) < x.num * (y.den : Int)) at h
  change x.num * (y.den : Int) ≤ y.num * (x.den : Int)
  omega

theorem lt_of_not_le {x y : QRat} (h : ¬ y ≤ x) : x < y := by
  change ¬ (y.num * (x.den : Int) ≤ x.num * (y.den : Int)) at h
  change x.num * (y.den : Int) < y.num * (x.den : Int)
  omega

theorem le_max_left (x y : QRat) : x ≤ max x y := by
  unfold max; split
  · assumption
  · exact le_refl x

theorem le_max_right (x y : QRat) : y ≤ max x y := by
  unfold max; split
  · exact le_refl y
  · rename_i h; exact le_of_lt (lt_of_not_le h)

theorem max_le {x y z : QRat} (hx : x ≤ z) (hy : y ≤ z) : max x y ≤ z := by
  unfold max; split <;> assumption

theorem eqv_le_iff {x x' y y' : QRat} (hx : x ≈ x') (hy : y ≈ y') : x ≤ y ↔ x' ≤ y' :=
  ⟨fun h => le_trans (le_of_eqv (eqv_symm hx)) (le_trans h (le_of_eqv hy)),
   fun h => le_trans (le_of_eqv hx) (le_trans h (le_of_eqv (eqv_symm hy)))⟩

theorem eqv_lt_iff {x x' y y' : QRat} (hx : x ≈ x') (hy : y ≈ y') : x < y ↔ x' < y' :=
  ⟨fun h => lt_of_le_of_lt (le_of_eqv (eqv_symm hx)) (lt_of_lt_of_le h (le_of_eqv hy)),
   fun h => lt_of_le_of_lt (le_of_eqv hx) (lt_of_lt_of_le h (le_of_eqv (eqv_symm hy)))⟩

/-! ### Zero & sign characterization -/

theorem zero_lt_iff (x : QRat) : (0 : QRat) < x ↔ 0 < x.num := by
  change (0 : Int) * (x.den : Int) < x.num * (1 : Int) ↔ 0 < x.num
  omega

theorem zero_le_iff (x : QRat) : (0 : QRat) ≤ x ↔ 0 ≤ x.num := by
  change (0 : Int) * (x.den : Int) ≤ x.num * (1 : Int) ↔ 0 ≤ x.num
  omega

theorem eqv_zero_iff (x : QRat) : x ≈ 0 ↔ x.num = 0 := by
  change x.num * (1 : Int) = (0 : Int) * (x.den : Int) ↔ x.num = 0
  omega

theorem lt_zero_iff (x : QRat) : x < (0 : QRat) ↔ x.num < 0 := by
  change x.num * (1 : Int) < (0 : Int) * (x.den : Int) ↔ x.num < 0
  omega

theorem le_zero_iff (x : QRat) : x ≤ (0 : QRat) ↔ x.num ≤ 0 := by
  change x.num * (1 : Int) ≤ (0 : Int) * (x.den : Int) ↔ x.num ≤ 0
  omega

theorem ofNat_pos {n : Nat} (hn : 0 < n) : (0 : QRat) < ofNat n := by
  rw [zero_lt_iff]; exact Int.natCast_pos.mpr hn

theorem ofNat_nonneg (n : Nat) : (0 : QRat) ≤ ofNat n := by
  rw [zero_le_iff]; exact Int.natCast_nonneg n

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n := by
  change (m : Int) * 1 ≤ (n : Int) * 1; omega

theorem ofNat_lt_ofNat {m n : Nat} (h : m < n) : ofNat m < ofNat n := by
  change (m : Int) * 1 < (n : Int) * 1; omega

theorem ofNat_add (m n : Nat) : ofNat (m + n) ≈ ofNat m + ofNat n := by
  change ((m + n : Nat) : Int) * ((1 * 1 : Nat) : Int) = ((m : Int) * 1 + (n : Int) * 1) * 1
  omega

theorem ofNat_mul (m n : Nat) : ofNat (m * n) ≈ ofNat m * ofNat n := by
  change ((m * n : Nat) : Int) * ((1 * 1 : Nat) : Int) = ((m : Int) * (n : Int)) * 1
  simp [Int.natCast_mul]

theorem ofNat_sub {m n : Nat} (h : n ≤ m) : ofNat (m - n) ≈ ofNat m - ofNat n := by
  change ((m - n : Nat) : Int) * ((1 * 1 : Nat) : Int) = ((m : Int) * 1 - (n : Int) * 1) * 1
  omega

theorem ofNat_pow (m n : Nat) : ofNat (m ^ n) ≈ ofNat m ^ n := by
  change ((m ^ n : Nat) : Int) * ((1 ^ n : Nat) : Int) = ((m : Int) ^ n) * 1
  simp [Int.natCast_pow]

/-! ### Ring & congruence lemmas -/

theorem add_comm (x y : QRat) : x + y ≈ y + x := by
  change (x.num * (y.den : Int) + y.num * (x.den : Int)) * ((y.den * x.den : Nat) : Int) =
         (y.num * (x.den : Int) + x.num * (y.den : Int)) * ((x.den * y.den : Nat) : Int)
  grind

theorem add_assoc (x y z : QRat) : (x + y) + z ≈ x + (y + z) := by
  change ((x.num * y.den + y.num * x.den) * z.den + z.num * ((x.den * y.den : Nat) : Int)) * ((x.den * (y.den * z.den) : Nat) : Int) =
         (x.num * ((y.den * z.den : Nat) : Int) + (y.num * z.den + z.num * y.den) * x.den) * (((x.den * y.den) * z.den : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem add_zero (x : QRat) : x + 0 ≈ x := by
  change (x.num * 1 + 0 * (x.den : Int)) * (x.den : Int) = x.num * ((x.den * 1 : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem zero_add (x : QRat) : 0 + x ≈ x :=
  eqv_trans (add_comm 0 x) (add_zero x)

theorem mul_comm (x y : QRat) : x * y ≈ y * x := by
  change (x.num * y.num) * ((y.den * x.den : Nat) : Int) = (y.num * x.num) * ((x.den * y.den : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem mul_assoc (x y z : QRat) : (x * y) * z ≈ x * (y * z) := by
  change ((x.num * y.num) * z.num) * ((x.den * (y.den * z.den) : Nat) : Int) =
         (x.num * (y.num * z.num)) * (((x.den * y.den) * z.den : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem mul_one (x : QRat) : x * 1 ≈ x := by
  change (x.num * 1) * (x.den : Int) = x.num * ((x.den * 1 : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem one_mul (x : QRat) : 1 * x ≈ x :=
  eqv_trans (mul_comm 1 x) (mul_one x)

theorem mul_zero (x : QRat) : x * 0 ≈ 0 := by
  change (x.num * 0) * 1 = 0 * ((x.den * 1 : Nat) : Int)
  grind

theorem zero_mul (x : QRat) : 0 * x ≈ 0 :=
  eqv_trans (mul_comm 0 x) (mul_zero x)

theorem mul_add (x y z : QRat) : x * (y + z) ≈ x * y + x * z := by
  change (x.num * (y.num * z.den + z.num * y.den)) * (((x.den * y.den) * (x.den * z.den) : Nat) : Int) =
         ((x.num * y.num) * ((x.den * z.den : Nat) : Int) + (x.num * z.num) * ((x.den * y.den : Nat) : Int)) * ((x.den * (y.den * z.den) : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem add_mul (x y z : QRat) : (x + y) * z ≈ x * z + y * z := by
  change ((x.num * y.den + y.num * x.den) * z.num) * (((x.den * z.den) * (y.den * z.den) : Nat) : Int) =
         ((x.num * z.num) * ((y.den * z.den : Nat) : Int) + (y.num * z.num) * ((x.den * z.den : Nat) : Int)) * (((x.den * y.den) * z.den : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem mul_sub (x y z : QRat) : x * (y - z) ≈ x * y - x * z := by
  change (x.num * (y.num * z.den - z.num * y.den)) * (((x.den * y.den) * (x.den * z.den) : Nat) : Int) =
         ((x.num * y.num) * ((x.den * z.den : Nat) : Int) - (x.num * z.num) * ((x.den * y.den : Nat) : Int)) * ((x.den * (y.den * z.den) : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem sub_mul (x y z : QRat) : (x - y) * z ≈ x * z - y * z := by
  change ((x.num * y.den - y.num * x.den) * z.num) * (((x.den * z.den) * (y.den * z.den) : Nat) : Int) =
         ((x.num * z.num) * ((y.den * z.den : Nat) : Int) - (y.num * z.num) * ((x.den * z.den : Nat) : Int)) * (((x.den * y.den) * z.den : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem sub_self (x : QRat) : x - x ≈ 0 := by
  change (x.num * x.den - x.num * x.den) * 1 = 0 * ((x.den * x.den : Nat) : Int)
  grind

theorem sub_eq_add_neg (x y : QRat) : x - y ≈ x + (-y) := by
  change (x.num * y.den - y.num * x.den) * ((x.den * y.den : Nat) : Int) =
         (x.num * y.den + (-y.num) * x.den) * ((x.den * y.den : Nat) : Int)
  grind

theorem add_congr {a b c d : QRat} (h1 : a ≈ b) (h2 : c ≈ d) : a + c ≈ b + d := by
  unfold eqv at h1 h2
  change (a.num * c.den + c.num * a.den) * ((b.den * d.den : Nat) : Int) =
         (b.num * d.den + d.num * b.den) * ((a.den * c.den : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem sub_congr {a b c d : QRat} (h1 : a ≈ b) (h2 : c ≈ d) : a - c ≈ b - d := by
  unfold eqv at h1 h2
  change (a.num * c.den - c.num * a.den) * ((b.den * d.den : Nat) : Int) =
         (b.num * d.den - d.num * b.den) * ((a.den * c.den : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem mul_congr {a b c d : QRat} (h1 : a ≈ b) (h2 : c ≈ d) : a * c ≈ b * d := by
  unfold eqv at h1 h2
  change (a.num * c.num) * ((b.den * d.den : Nat) : Int) =
         (b.num * d.num) * ((a.den * c.den : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem neg_congr {a b : QRat} (h : a ≈ b) : -a ≈ -b := by
  unfold eqv at h
  change (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int)
  grind

theorem abs_congr {a b : QRat} (h : a ≈ b) : abs a ≈ abs b := by
  unfold eqv at h
  change (a.num.natAbs : Int) * (b.den : Int) = (b.num.natAbs : Int) * (a.den : Int)
  have ha := den_int_pos a
  have hb := den_int_pos b
  by_cases ha0 : 0 ≤ a.num
  · by_cases hb0 : 0 ≤ b.num
    · have h1 : (a.num.natAbs : Int) = a.num := by omega
      have h2 : (b.num.natAbs : Int) = b.num := by omega
      rw [h1, h2]; exact h
    · have h1 : 0 ≤ a.num * (b.den : Int) := Int.mul_nonneg ha0 (Int.le_of_lt hb)
      have h2 : b.num * (a.den : Int) < 0 := Int.mul_neg_of_neg_of_pos (by omega) ha
      omega
  · by_cases hb0 : 0 ≤ b.num
    · have h1 : a.num * (b.den : Int) < 0 := Int.mul_neg_of_neg_of_pos (by omega) hb
      have h2 : 0 ≤ b.num * (a.den : Int) := Int.mul_nonneg hb0 (Int.le_of_lt ha)
      omega
    · have h1 : (a.num.natAbs : Int) = -a.num := by omega
      have h2 : (b.num.natAbs : Int) = -b.num := by omega
      rw [h1, h2, Int.neg_mul, Int.neg_mul, h]

theorem pow_zero (x : QRat) : x ^ 0 ≈ 1 := by
  change (x.num ^ 0) * 1 = 1 * ((x.den ^ 0 : Nat) : Int)
  simp

theorem pow_succ (x : QRat) (n : Nat) : x ^ (n + 1) ≈ (x ^ n) * x := by
  change (x.num ^ (n + 1)) * ((x.den ^ n * x.den : Nat) : Int) =
         (x.num ^ n * x.num) * ((x.den ^ (n + 1) : Nat) : Int)
  simp [Int.pow_succ, Nat.pow_succ]

theorem pow_congr {a b : QRat} (h : a ≈ b) (n : Nat) : a ^ n ≈ b ^ n := by
  induction n with
  | zero => exact eqv_trans (pow_zero a) (eqv_symm (pow_zero b))
  | succ n ih =>
    exact eqv_trans (pow_succ a n) (eqv_trans (mul_congr ih h) (eqv_symm (pow_succ b n)))

theorem pow_nonneg {x : QRat} (hx : (0 : QRat) ≤ x) (n : Nat) : (0 : QRat) ≤ x ^ n := by
  rw [zero_le_iff] at hx ⊢
  exact Int.pow_nonneg hx

theorem pow_pos {x : QRat} (hx : (0 : QRat) < x) (n : Nat) : (0 : QRat) < x ^ n := by
  rw [zero_lt_iff] at hx ⊢
  induction n with
  | zero =>
    change 0 < x.num ^ 0
    rw [Int.pow_zero]; omega
  | succ k ih =>
    change 0 < x.num ^ (k + 1)
    rw [Int.pow_succ]
    exact Int.mul_pos ih hx

theorem pow_le_one {x : QRat} (hx0 : (0 : QRat) ≤ x) (hx1 : x ≤ 1) (n : Nat) : x ^ n ≤ 1 := by
  induction n with
  | zero => exact le_of_eqv (pow_zero x)
  | succ k ih =>
    have h1 : (x ^ k) * x ≤ 1 * x := by
      change (x.num ^ k * x.num) * ((1 * x.den : Nat) : Int) ≤ (1 * x.num) * ((x.den ^ k * x.den : Nat) : Int)
      change (x.num ^ k) * 1 ≤ 1 * ((x.den ^ k : Nat) : Int) at ih
      rw [zero_le_iff] at hx0
      have hden := den_int_pos x
      have hmul : (x.num ^ k) * (x.num * (x.den : Int)) ≤ ((x.den ^ k : Nat) : Int) * (x.num * (x.den : Int)) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.mul_nonneg hx0 (Int.le_of_lt hden))
      simp only [Int.natCast_mul]
      grind
    have h2 : (1 : QRat) * x ≤ 1 := le_trans (le_of_eqv (one_mul x)) hx1
    exact le_trans (le_of_eqv (pow_succ x k)) (le_trans h1 h2)

theorem pow_add (x : QRat) (m n : Nat) : x ^ (m + n) ≈ (x ^ m) * (x ^ n) := by
  change (x.num ^ (m + n)) * ((x.den ^ m * x.den ^ n : Nat) : Int) =
         (x.num ^ m * x.num ^ n) * ((x.den ^ (m + n) : Nat) : Int)
  rw [Int.pow_add, Nat.pow_add]

/-! ### Inverse and division lemmas -/

theorem inv_pos_num {x : QRat} (hx : (0 : QRat) < x) : (inv x).num = (x.den : Int) := by
  rw [zero_lt_iff] at hx
  unfold inv
  simp [hx]

theorem inv_pos_den {x : QRat} (hx : (0 : QRat) < x) : ((inv x).den : Int) = x.num := by
  rw [zero_lt_iff] at hx
  unfold inv
  simp [hx]
  omega

theorem inv_pos {x : QRat} (hx : (0 : QRat) < x) : (0 : QRat) < inv x := by
  rw [zero_lt_iff, inv_pos_num hx]
  exact den_int_pos x

theorem mul_inv_cancel_pos {x : QRat} (hx : (0 : QRat) < x) : x * inv x ≈ 1 := by
  change (x.num * (inv x).num) * 1 = 1 * ((x.den * (inv x).den : Nat) : Int)
  rw [Int.natCast_mul, inv_pos_num hx, inv_pos_den hx]
  grind

theorem mul_inv_cancel {x : QRat} (hx : ¬ (x ≈ 0)) : x * inv x ≈ 1 := by
  have hne : x.num ≠ 0 := fun h => hx ((eqv_zero_iff x).mpr h)
  by_cases hpos : 0 < x.num
  · exact mul_inv_cancel_pos ((zero_lt_iff x).mpr hpos)
  · have hneg : x.num < 0 := by omega
    unfold inv
    simp [hpos, hneg]
    change (x.num * -(x.den : Int)) * 1 = 1 * ((x.den * x.num.natAbs : Nat) : Int)
    rw [Int.natCast_mul]
    have habs : (x.num.natAbs : Int) = -x.num := by omega
    rw [habs]
    grind

theorem inv_mul_cancel {x : QRat} (hx : ¬ (x ≈ 0)) : inv x * x ≈ 1 :=
  eqv_trans (mul_comm (inv x) x) (mul_inv_cancel hx)

theorem div_mul_cancel {x y : QRat} (hy : ¬ (y ≈ 0)) : (x / y) * y ≈ x := by
  change (x * inv y) * y ≈ x
  exact eqv_trans (mul_assoc x (inv y) y) (eqv_trans (mul_congr (eqv_refl x) (inv_mul_cancel hy)) (mul_one x))

theorem mul_div_cancel {x y : QRat} (hy : ¬ (y ≈ 0)) : y * (x / y) ≈ x :=
  eqv_trans (mul_comm y (x / y)) (div_mul_cancel hy)

theorem div_pos_num {x y : QRat} (hy : (0 : QRat) < y) : (x / y).num = x.num * (y.den : Int) := by
  change x.num * (inv y).num = x.num * (y.den : Int)
  rw [inv_pos_num hy]

theorem div_pos_den {x y : QRat} (hy : (0 : QRat) < y) : ((x / y).den : Int) = (x.den : Int) * y.num := by
  change ((x.den * (inv y).den : Nat) : Int) = (x.den : Int) * y.num
  rw [Int.natCast_mul, inv_pos_den hy]

theorem div_congr {a b c d : QRat} (h1 : a ≈ b) (h2 : c ≈ d) (hc : (0 : QRat) < c) : a / c ≈ b / d := by
  have hd : (0 : QRat) < d := (eqv_lt_iff (eqv_refl 0) h2).mp hc
  unfold eqv
  rw [div_pos_num hc, div_pos_den hc, div_pos_num hd, div_pos_den hd]
  unfold eqv at h1 h2
  grind

theorem div_add_div_same (a b c : QRat) : a / c + b / c ≈ (a + b) / c := by
  change (a * inv c) + (b * inv c) ≈ (a + b) * inv c
  exact eqv_symm (add_mul a b (inv c))

theorem div_sub_div_same (a b c : QRat) : a / c - b / c ≈ (a - b) / c := by
  change (a * inv c) - (b * inv c) ≈ (a - b) * inv c
  exact eqv_symm (sub_mul a b (inv c))

theorem mul_div_assoc (a b c : QRat) : a * (b / c) ≈ (a * b) / c :=
  eqv_symm (mul_assoc a b (inv c))

theorem div_self_pos {x : QRat} (hx : (0 : QRat) < x) : x / x ≈ 1 :=
  mul_inv_cancel_pos hx

theorem div_pos_of_pos {x y : QRat} (hx : (0 : QRat) < x) (hy : (0 : QRat) < y) : (0 : QRat) < x / y := by
  rw [zero_lt_iff, div_pos_num hy]
  rw [zero_lt_iff] at hx
  exact Int.mul_pos hx (den_int_pos y)

theorem div_nonneg_of_nonneg_pos {x y : QRat} (hx : (0 : QRat) ≤ x) (hy : (0 : QRat) < y) : (0 : QRat) ≤ x / y := by
  rw [zero_le_iff, div_pos_num hy]
  rw [zero_le_iff] at hx
  exact Int.mul_nonneg hx (Int.le_of_lt (den_int_pos y))

theorem div_mul_div_pos {a b c d : QRat} (hb : (0 : QRat) < b) (hd : (0 : QRat) < d) :
    (a / b) * (c / d) ≈ (a * c) / (b * d) := by
  have hbd : (0 : QRat) < b * d := by
    rw [zero_lt_iff] at hb hd ⊢; exact Int.mul_pos hb hd
  unfold eqv
  change ((a / b).num * (c / d).num) * ((a * c) / (b * d)).den =
         ((a * c) / (b * d)).num * (((a / b).den * (c / d).den : Nat) : Int)
  rw [Int.natCast_mul, div_pos_num hb, div_pos_den hb, div_pos_num hd, div_pos_den hd,
      div_pos_num hbd, div_pos_den hbd]
  change (a.num * b.den * (c.num * d.den)) * (((a.den * c.den : Nat) : Int) * (b.num * d.num)) =
         (a.num * c.num * ((b.den * d.den : Nat) : Int)) * (a.den * b.num * (c.den * d.num))
  simp only [Int.natCast_mul]; grind

theorem div_div_pos {a b c : QRat} (hb : (0 : QRat) < b) (hc : (0 : QRat) < c) :
    a / (b / c) ≈ (a * c) / b := by
  have hbc : (0 : QRat) < b / c := div_pos_of_pos hb hc
  unfold eqv
  rw [div_pos_num hbc, div_pos_den hbc, div_pos_num hb, div_pos_den hb, div_pos_num hc, div_pos_den hc]
  change a.num * (b.den * c.num) * (((a.den * c.den : Nat) : Int) * b.num) =
         (a.num * c.num) * b.den * (a.den * (b.num * c.den))
  simp only [Int.natCast_mul]; grind

theorem div_pow_pos {a b : QRat} (hb : (0 : QRat) < b) (n : Nat) :
    (a / b) ^ n ≈ (a ^ n) / (b ^ n) := by
  have hbn : (0 : QRat) < b ^ n := pow_pos hb n
  unfold eqv
  change ((a / b).num ^ n) * ((a ^ n) / (b ^ n)).den =
         ((a ^ n) / (b ^ n)).num * (((a / b).den ^ n : Nat) : Int)
  rw [Int.natCast_pow, div_pos_num hb, div_pos_den hb, div_pos_num hbn, div_pos_den hbn]
  change (a.num * b.den) ^ n * ((a.den ^ n : Nat) * b.num ^ n) =
         (a.num ^ n * (b.den ^ n : Nat)) * (a.den * b.num) ^ n
  simp only [Int.mul_pow, Int.natCast_pow]

/-! ### Ordered ring lemmas -/

theorem add_le_add_left {a b : QRat} (h : a ≤ b) (c : QRat) : c + a ≤ c + b := by
  change a.num * b.den ≤ b.num * a.den at h
  change (c.num * a.den + a.num * c.den) * ((c.den * b.den : Nat) : Int) ≤
         (c.num * b.den + b.num * c.den) * ((c.den * a.den : Nat) : Int)
  have hc := den_int_pos c
  have hcc : 0 ≤ (c.den : Int) * (c.den : Int) := Int.mul_nonneg (Int.le_of_lt hc) (Int.le_of_lt hc)
  have hm := Int.mul_le_mul_of_nonneg_right h hcc
  simp only [Int.natCast_mul]
  grind

theorem add_le_add_right {a b : QRat} (h : a ≤ b) (c : QRat) : a + c ≤ b + c :=
  (eqv_le_iff (add_comm c a) (add_comm c b)).mp (add_le_add_left h c)

theorem add_le_add {a b c d : QRat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add_left {a b : QRat} (h : a < b) (c : QRat) : c + a < c + b := by
  change a.num * b.den < b.num * a.den at h
  change (c.num * a.den + a.num * c.den) * ((c.den * b.den : Nat) : Int) <
         (c.num * b.den + b.num * c.den) * ((c.den * a.den : Nat) : Int)
  have hc := den_int_pos c
  have hcc : 0 < (c.den : Int) * (c.den : Int) := Int.mul_pos hc hc
  have hm := Int.mul_lt_mul_of_pos_right h hcc
  simp only [Int.natCast_mul]
  grind

theorem add_lt_add_right {a b : QRat} (h : a < b) (c : QRat) : a + c < b + c :=
  (eqv_lt_iff (add_comm c a) (add_comm c b)).mp (add_lt_add_left h c)

theorem add_lt_add {a b c d : QRat} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem add_nonneg {a b : QRat} (ha : (0 : QRat) ≤ a) (hb : (0 : QRat) ≤ b) : (0 : QRat) ≤ a + b :=
  le_trans (le_of_eqv (eqv_symm (add_zero 0))) (add_le_add ha hb)

theorem add_pos {a b : QRat} (ha : (0 : QRat) < a) (hb : (0 : QRat) < b) : (0 : QRat) < a + b :=
  lt_of_le_of_lt (le_of_eqv (eqv_symm (add_zero 0))) (add_lt_add ha hb)

theorem add_pos_of_pos_of_nonneg {a b : QRat} (ha : (0 : QRat) < a) (hb : (0 : QRat) ≤ b) : (0 : QRat) < a + b :=
  lt_of_le_of_lt (le_of_eqv (eqv_symm (add_zero 0)))
    (lt_of_lt_of_le (add_lt_add_right ha 0) (add_le_add_left hb a))

theorem sub_nonneg_iff {a b : QRat} : (0 : QRat) ≤ a - b ↔ b ≤ a := by
  change (0 : Int) * ((a.den * b.den : Nat) : Int) ≤ (a.num * b.den - b.num * a.den) * 1 ↔
         b.num * a.den ≤ a.num * b.den
  omega

theorem sub_pos_iff {a b : QRat} : (0 : QRat) < a - b ↔ b < a := by
  change (0 : Int) * ((a.den * b.den : Nat) : Int) < (a.num * b.den - b.num * a.den) * 1 ↔
         b.num * a.den < a.num * b.den
  omega

theorem neg_le_neg {a b : QRat} (h : a ≤ b) : -b ≤ -a := by
  change a.num * b.den ≤ b.num * a.den at h
  change (-b.num) * a.den ≤ (-a.num) * b.den
  rw [Int.neg_mul, Int.neg_mul]; omega

theorem sub_le_sub {a b c d : QRat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  have h := add_le_add h1 (neg_le_neg h2)
  exact (eqv_le_iff (eqv_symm (sub_eq_add_neg a c)) (eqv_symm (sub_eq_add_neg b d))).mp h

theorem mul_nonneg {a b : QRat} (ha : (0 : QRat) ≤ a) (hb : (0 : QRat) ≤ b) : (0 : QRat) ≤ a * b := by
  rw [zero_le_iff] at ha hb ⊢
  exact Int.mul_nonneg ha hb

theorem mul_pos {a b : QRat} (ha : (0 : QRat) < a) (hb : (0 : QRat) < b) : (0 : QRat) < a * b := by
  rw [zero_lt_iff] at ha hb ⊢
  exact Int.mul_pos ha hb

theorem mul_le_mul_of_nonneg_left {a b c : QRat} (h : a ≤ b) (hc : (0 : QRat) ≤ c) : c * a ≤ c * b := by
  change a.num * b.den ≤ b.num * a.den at h
  rw [zero_le_iff] at hc
  change (c.num * a.num) * ((c.den * b.den : Nat) : Int) ≤ (c.num * b.num) * ((c.den * a.den : Nat) : Int)
  have hcd : 0 ≤ c.num * (c.den : Int) := Int.mul_nonneg hc (Int.le_of_lt (den_int_pos c))
  have hm := Int.mul_le_mul_of_nonneg_right h hcd
  simp only [Int.natCast_mul]
  grind

theorem mul_le_mul_of_nonneg_right {a b c : QRat} (h : a ≤ b) (hc : (0 : QRat) ≤ c) : a * c ≤ b * c :=
  (eqv_le_iff (mul_comm c a) (mul_comm c b)).mp (mul_le_mul_of_nonneg_left h hc)

theorem mul_lt_mul_of_pos_left {a b c : QRat} (h : a < b) (hc : (0 : QRat) < c) : c * a < c * b := by
  change a.num * b.den < b.num * a.den at h
  rw [zero_lt_iff] at hc
  change (c.num * a.num) * ((c.den * b.den : Nat) : Int) < (c.num * b.num) * ((c.den * a.den : Nat) : Int)
  have hcd : 0 < c.num * (c.den : Int) := Int.mul_pos hc (den_int_pos c)
  have hm := Int.mul_lt_mul_of_pos_right h hcd
  simp only [Int.natCast_mul]
  grind

theorem mul_lt_mul_of_pos_right {a b c : QRat} (h : a < b) (hc : (0 : QRat) < c) : a * c < b * c :=
  (eqv_lt_iff (mul_comm c a) (mul_comm c b)).mp (mul_lt_mul_of_pos_left h hc)

theorem le_of_mul_le_mul_left {a b c : QRat} (hc : (0 : QRat) < c) (h : c * a ≤ c * b) : a ≤ b := by
  have h1 : inv c * (c * a) ≤ inv c * (c * b) := mul_le_mul_of_nonneg_left h (le_of_lt (inv_pos hc))
  have ha : inv c * (c * a) ≈ a :=
    eqv_trans (eqv_symm (mul_assoc (inv c) c a))
      (eqv_trans (mul_congr (inv_mul_cancel (by rw [eqv_zero_iff]; rw [zero_lt_iff] at hc; omega)) (eqv_refl a)) (one_mul a))
  have hb : inv c * (c * b) ≈ b :=
    eqv_trans (eqv_symm (mul_assoc (inv c) c b))
      (eqv_trans (mul_congr (inv_mul_cancel (by rw [eqv_zero_iff]; rw [zero_lt_iff] at hc; omega)) (eqv_refl b)) (one_mul b))
  exact (eqv_le_iff ha hb).mp h1

theorem le_of_mul_le_mul_right {a b c : QRat} (hc : (0 : QRat) < c) (h : a * c ≤ b * c) : a ≤ b :=
  le_of_mul_le_mul_left hc ((eqv_le_iff (mul_comm a c) (mul_comm b c)).mp h)

theorem div_le_iff {a b c : QRat} (hb : (0 : QRat) < b) : a / b ≤ c ↔ a ≤ c * b := by
  have hbne : ¬ (b ≈ 0) := by rw [eqv_zero_iff]; rw [zero_lt_iff] at hb; omega
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hb)
    exact (eqv_le_iff (div_mul_cancel hbne) (eqv_refl _)).mp h1
  · intro h
    have h1 : (a / b) * b ≤ c * b := (eqv_le_iff (eqv_symm (div_mul_cancel hbne)) (eqv_refl _)).mp h
    exact le_of_mul_le_mul_right hb h1

theorem le_div_iff {a b c : QRat} (hc : (0 : QRat) < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hcne : ¬ (c ≈ 0) := by rw [eqv_zero_iff]; rw [zero_lt_iff] at hc; omega
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    exact (eqv_le_iff (eqv_refl _) (div_mul_cancel hcne)).mp h1
  · intro h
    have h1 : a * c ≤ (b / c) * c := (eqv_le_iff (eqv_refl _) (eqv_symm (div_mul_cancel hcne))).mp h
    exact le_of_mul_le_mul_right hc h1

theorem div_lt_iff {a b c : QRat} (hb : (0 : QRat) < b) : a / b < c ↔ a < c * b := by
  have hbne : ¬ (b ≈ 0) := by rw [eqv_zero_iff]; rw [zero_lt_iff] at hb; omega
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hb
    exact (eqv_lt_iff (div_mul_cancel hbne) (eqv_refl _)).mp h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hb)
    have hr : (c * b) * inv b ≈ c :=
      eqv_trans (mul_assoc c b (inv b)) (eqv_trans (mul_congr (eqv_refl c) (mul_inv_cancel_pos hb)) (mul_one c))
    exact (eqv_lt_iff (eqv_refl (a / b)) hr).mp h1

theorem div_le_div_iff {a b c d : QRat} (hb : (0 : QRat) < b) (hd : (0 : QRat) < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  rw [div_le_iff hb]
  have h1 : (c / d) * b ≈ (c * b) / d := by
    change (c * inv d) * b ≈ (c * b) * inv d
    exact eqv_trans (mul_assoc c (inv d) b)
      (eqv_trans (mul_congr (eqv_refl c) (mul_comm (inv d) b)) (eqv_symm (mul_assoc c b (inv d))))
  rw [eqv_le_iff (eqv_refl a) h1, le_div_iff hd]

theorem div_le_div_of_le_pos {a b c : QRat} (h : a ≤ b) (hc : (0 : QRat) < c) : a / c ≤ b / c :=
  mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))

theorem sq_nonneg (x : QRat) : (0 : QRat) ≤ x * x := by
  rw [zero_le_iff]
  change 0 ≤ x.num * x.num
  by_cases h : 0 ≤ x.num
  · exact Int.mul_nonneg h h
  · have h2 : 0 ≤ (-x.num) * (-x.num) := Int.mul_nonneg (by omega) (by omega)
    have h3 : (-x.num) * (-x.num) = x.num * x.num := by grind
    omega

/-! ### Absolute value lemmas -/

theorem abs_nonneg (x : QRat) : (0 : QRat) ≤ abs x := by
  rw [zero_le_iff]; exact Int.natCast_nonneg _

theorem abs_of_nonneg {x : QRat} (hx : (0 : QRat) ≤ x) : abs x ≈ x := by
  rw [zero_le_iff] at hx
  change (x.num.natAbs : Int) * (x.den : Int) = x.num * (x.den : Int)
  have : (x.num.natAbs : Int) = x.num := by omega
  rw [this]

theorem abs_neg (x : QRat) : abs (-x) ≈ abs x := by
  change ((-x.num).natAbs : Int) * (x.den : Int) = (x.num.natAbs : Int) * (x.den : Int)
  simp [Int.natAbs_neg]

theorem abs_sub_comm (x y : QRat) : abs (x - y) ≈ abs (y - x) := by
  have h : -(x - y) ≈ y - x := by
    change (-(x.num * y.den - y.num * x.den)) * ((y.den * x.den : Nat) : Int) =
           (y.num * x.den - x.num * y.den) * ((x.den * y.den : Nat) : Int)
    simp only [Int.natCast_mul]; grind
  exact eqv_trans (eqv_symm (abs_neg (x - y))) (abs_congr h)

theorem abs_le_iff {x y : QRat} : abs x ≤ y ↔ (-y ≤ x ∧ x ≤ y) := by
  change (x.num.natAbs : Int) * (y.den : Int) ≤ y.num * (x.den : Int) ↔
         (-y.num) * (x.den : Int) ≤ x.num * (y.den : Int) ∧ x.num * (y.den : Int) ≤ y.num * (x.den : Int)
  rw [Int.neg_mul]
  have hy := den_int_pos y
  by_cases h : 0 ≤ x.num
  · have : (x.num.natAbs : Int) = x.num := by omega
    rw [this]
    have hx0 : 0 ≤ x.num * (y.den : Int) := Int.mul_nonneg h (Int.le_of_lt hy)
    omega
  · have : (x.num.natAbs : Int) = -x.num := by omega
    rw [this, Int.neg_mul]
    have hx0 : x.num * (y.den : Int) < 0 := Int.mul_neg_of_neg_of_pos (by omega) hy
    omega

theorem abs_mul (x y : QRat) : abs (x * y) ≈ abs x * abs y := by
  change ((x.num * y.num).natAbs : Int) * ((x.den * y.den : Nat) : Int) =
         ((x.num.natAbs : Int) * (y.num.natAbs : Int)) * ((x.den * y.den : Nat) : Int)
  rw [Int.natAbs_mul, Int.natCast_mul]

theorem abs_add_le (x y : QRat) : abs (x + y) ≤ abs x + abs y := by
  change ((x.num * y.den + y.num * x.den).natAbs : Int) * ((x.den * y.den : Nat) : Int) ≤
         ((x.num.natAbs : Int) * y.den + (y.num.natAbs : Int) * x.den) * ((x.den * y.den : Nat) : Int)
  have hxy : 0 ≤ ((x.den * y.den : Nat) : Int) := Int.natCast_nonneg _
  apply Int.mul_le_mul_of_nonneg_right _ hxy
  have htri : ((x.num * (y.den : Int) + y.num * (x.den : Int)).natAbs : Int) ≤
              ((x.num * (y.den : Int)).natAbs : Int) + ((y.num * (x.den : Int)).natAbs : Int) := by
    have hnat := Int.natAbs_add_le (x.num * (y.den : Int)) (y.num * (x.den : Int))
    omega
  have hm1 : ((x.num * (y.den : Int)).natAbs : Int) = (x.num.natAbs : Int) * (y.den : Int) := by
    rw [Int.natAbs_mul, Int.natCast_mul, Int.natAbs_natCast]
  have hm2 : ((y.num * (x.den : Int)).natAbs : Int) = (y.num.natAbs : Int) * (x.den : Int) := by
    rw [Int.natAbs_mul, Int.natCast_mul, Int.natAbs_natCast]
  omega

theorem abs_sub_le (x y : QRat) : abs (x - y) ≤ abs x + abs y := by
  have h1 : abs (x - y) ≈ abs (x + (-y)) := abs_congr (sub_eq_add_neg x y)
  have h2 : abs (x + (-y)) ≤ abs x + abs (-y) := abs_add_le x (-y)
  have h3 : abs x + abs (-y) ≈ abs x + abs y := add_congr (eqv_refl _) (abs_neg y)
  exact (eqv_le_iff (eqv_symm h1) h3).mp h2

theorem abs_pow (x : QRat) (n : Nat) : abs (x ^ n) ≈ (abs x) ^ n := by
  induction n with
  | zero =>
    have h1 : abs (x ^ 0) ≈ abs 1 := abs_congr (pow_zero x)
    have h2 : abs (1 : QRat) ≈ 1 := abs_of_nonneg (ofNat_nonneg 1)
    exact eqv_trans h1 (eqv_trans h2 (eqv_symm (pow_zero (abs x))))
  | succ k ih =>
    have h1 : abs (x ^ (k + 1)) ≈ abs (x ^ k * x) := abs_congr (pow_succ x k)
    have h2 : abs (x ^ k * x) ≈ abs (x ^ k) * abs x := abs_mul (x ^ k) x
    have h3 : abs (x ^ k) * abs x ≈ (abs x ^ k) * abs x := mul_congr ih (eqv_refl _)
    exact eqv_trans h1 (eqv_trans h2 (eqv_trans h3 (eqv_symm (pow_succ (abs x) k))))

/-! ### Projection simp lemmas & algebraic ring macro -/

@[simp] theorem add_num (x y : QRat) : (x + y).num = x.num * (y.den : Int) + y.num * (x.den : Int) := rfl
@[simp] theorem add_den (x y : QRat) : (x + y).den = x.den * y.den := rfl
@[simp] theorem sub_num (x y : QRat) : (x - y).num = x.num * (y.den : Int) - y.num * (x.den : Int) := rfl
@[simp] theorem sub_den (x y : QRat) : (x - y).den = x.den * y.den := rfl
@[simp] theorem mul_num (x y : QRat) : (x * y).num = x.num * y.num := rfl
@[simp] theorem mul_den (x y : QRat) : (x * y).den = x.den * y.den := rfl
@[simp] theorem neg_num (x : QRat) : (-x).num = -x.num := rfl
@[simp] theorem neg_den (x : QRat) : (-x).den = x.den := rfl
@[simp] theorem ofNat_num (n : Nat) : (ofNat n).num = (n : Int) := rfl
@[simp] theorem ofNat_den (n : Nat) : (ofNat n).den = 1 := rfl
@[simp] theorem ofInt_num (z : Int) : (ofInt z).num = z := rfl
@[simp] theorem ofInt_den (z : Int) : (ofInt z).den = 1 := rfl
@[simp] theorem literal_num (n : Nat) : (@OfNat.ofNat QRat n (instOfNat n)).num = (n : Int) := rfl
@[simp] theorem literal_den (n : Nat) : (@OfNat.ofNat QRat n (instOfNat n)).den = 1 := rfl

macro "qrat_ring" : tactic =>
  `(tactic| (
    unfold QRat.eqv
    simp only [QRat.add_num, QRat.add_den, QRat.sub_num, QRat.sub_den,
               QRat.mul_num, QRat.mul_den, QRat.neg_num, QRat.neg_den,
               QRat.ofNat_num, QRat.ofNat_den, QRat.ofInt_num, QRat.ofInt_den,
               QRat.literal_num, QRat.literal_den,
               Int.natCast_mul, Int.natCast_add]
    dsimp only [OfNat.ofNat, QRat.ofNat, QRat.ofInt]
    grind))

end QRat

end AdelicTransfer
