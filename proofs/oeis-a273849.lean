import OMAStatements.S_oeis_a273849
import Mathlib

namespace AA

open OMA.S_oeis_a273849

lemma sg (code t : ℕ) (f g : ℤ → ℤ → Bool)
    (hf : ∀ i j, cell code t i j = f i j)
    (h : ∀ (i j : ℤ) (c n1 n2 n3 n4 : Bool), f i j = c → f (i + 1) j = n1 → f (i - 1) j = n2 →
      f i (j + 1) = n3 → f i (j - 1) = n4 →
      g i j = code.testBit (c.toNat + 2 * (n1.toNat + n2.toNat + n3.toNat + n4.toNat))) :
    ∀ i j, cell code (t + 1) i j = g i j := by
  intro i j
  show code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat +
      (cell code t i (j - 1)).toNat)) = g i j
  rw [hf, hf, hf, hf, hf]
  exact (h i j _ _ _ _ _ rfl rfl rfl rfl rfl).symm

def q0 (i j : ℤ) : Bool := decide (i = 0 ∧ j = 0)
def q1 (i j : ℤ) : Bool := decide (¬(-1 ≤ i + j ∧ i + j ≤ 1 ∧ -1 ≤ i - j ∧ i - j ≤ 1))
def q2 (i j : ℤ) : Bool := decide (¬((i = 1 ∨ i = -1) ∧ (j = 1 ∨ j = -1)))
def q3 (i j : ℤ) : Bool :=
  decide (¬((i = 0 ∧ (j = 1 ∨ j = -1)) ∨ (j = 0 ∧ (i = 1 ∨ i = -1))))
def q4 (i j : ℤ) : Bool := decide (¬((i = 0 ∧ j = 0) ∨ ((i = 1 ∨ i = -1) ∧ (j = 1 ∨ j = -1))))
def q5 (_ _ : ℤ) : Bool := true

lemma k0 (i j : ℤ) : cell 969 0 i j = q0 i j := rfl

lemma k1 : ∀ i j, cell 969 1 i j = q1 i j := by
  refine sg 969 0 q0 q1 k0 ?_
  intro i j c n1 n2 n3 n4 h0 h1 h2 h3 h4
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;>
    simp [q0, q1, Nat.testBit_eq_decide_div_mod_eq] at * <;> omega

lemma k2 : ∀ i j, cell 969 2 i j = q2 i j := by
  refine sg 969 1 q1 q2 k1 ?_
  intro i j c n1 n2 n3 n4 h0 h1 h2 h3 h4
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;>
    simp [q1, q2, Nat.testBit_eq_decide_div_mod_eq] at * <;> omega

lemma k3 : ∀ i j, cell 969 3 i j = q3 i j := by
  refine sg 969 2 q2 q3 k2 ?_
  intro i j c n1 n2 n3 n4 h0 h1 h2 h3 h4
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;>
    simp [q2, q3, Nat.testBit_eq_decide_div_mod_eq] at * <;> omega

lemma k4 : ∀ i j, cell 969 4 i j = q4 i j := by
  refine sg 969 3 q3 q4 k3 ?_
  intro i j c n1 n2 n3 n4 h0 h1 h2 h3 h4
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;>
    simp [q3, q4, Nat.testBit_eq_decide_div_mod_eq] at * <;> omega

lemma k5 : ∀ i j, cell 969 5 i j = q5 i j := by
  refine sg 969 4 q4 q5 k4 ?_
  intro i j c n1 n2 n3 n4 h0 h1 h2 h3 h4
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;>
    simp [q4, q5, Nat.testBit_eq_decide_div_mod_eq] at * <;> omega

lemma kN (n : ℕ) : ∀ i j, cell 969 (n + 5) i j = q5 i j := by
  induction n with
  | zero => exact k5
  | succ k ih =>
    refine sg 969 (k + 5) q5 q5 ih ?_
    intro i j c n1 n2 n3 n4 h0 h1 h2 h3 h4
    cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;>
      simp [q5, Nat.testBit_eq_decide_div_mod_eq] at *

lemma m0 : onCount 969 0 = 1 := by
  unfold onCount; simp only [k0]; decide

lemma m1 : onCount 969 1 = 4 := by
  unfold onCount; simp only [k1]; decide

lemma m2 : onCount 969 2 = 21 := by
  unfold onCount; simp only [k2]; decide

lemma m3 : onCount 969 3 = 45 := by
  unfold onCount; simp only [k3]; decide

lemma m4 : onCount 969 4 = 76 := by
  unfold onCount; simp only [k4]; decide

lemma mN (n : ℕ) : onCount 969 (n + 5) = (2 * (n + 5) + 1) ^ 2 := by
  unfold onCount
  simp only [kN, q5]
  simp
  ring

lemma as2 (n : ℕ) : a (n + 1) = a n + (onCount 969 (n + 1) : ℤ) := by
  unfold a
  rw [Finset.sum_range_succ]

lemma a00 : a 0 = 1 := by
  unfold a; simp [m0]

lemma a01 : a 1 = 5 := by
  rw [as2, a00, m1]; norm_num

lemma a02 : a 2 = 26 := by
  rw [as2, a01, m2]; norm_num

lemma a03 : a 3 = 71 := by
  rw [as2, a02, m3]; norm_num

lemma a04 : a 4 = 147 := by
  rw [as2, a03, m4]; norm_num

lemma acl2 (n : ℕ) : 3 * a (n + 4) =
    4 * ((n : ℤ) + 4) ^ 3 + 12 * ((n : ℤ) + 4) ^ 2 + 11 * ((n : ℤ) + 4) - 51 := by
  induction n with
  | zero => rw [a04]; norm_num
  | succ k ih =>
    rw [show k + 1 + 4 = (k + 4) + 1 by ring, as2, show k + 4 + 1 = k + 5 by ring, mN]
    push_cast
    linarith

lemma aq2 (n : ℕ) : (a (n + 4) : ℚ) =
    (4 * ((n : ℚ) + 4) ^ 3 + 12 * ((n : ℚ) + 4) ^ 2 + 11 * ((n : ℚ) + 4) - 51) / 3 := by
  have h := acl2 n
  have h2 : (3 : ℚ) * (a (n + 4) : ℚ) =
      4 * ((n : ℚ) + 4) ^ 3 + 12 * ((n : ℚ) + 4) ^ 2 + 11 * ((n : ℚ) + 4) - 51 := by
    exact_mod_cast h
  linarith

open PowerSeries in
lemma ct2 (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_mk]

end AA

set_option maxHeartbeats 1600000 in
open OMA.S_oeis_a273849 AA in
theorem OMA.solution : type_of% @OMA.S_oeis_a273849.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [aq2]
    push_cast
    ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    simp only [show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega,
      show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega]
    have f8 := aq2 (m + 4)
    have f7 := aq2 (m + 3)
    have f6 := aq2 (m + 2)
    have f5 := aq2 (m + 1)
    have f4 := aq2 m
    rw [show m + 4 + 4 = m + 8 by ring] at f8
    rw [show m + 3 + 4 = m + 7 by ring] at f7
    rw [show m + 2 + 4 = m + 6 by ring] at f6
    rw [show m + 1 + 4 = m + 5 by ring] at f5
    rw [f8, f7, f6, f5, f4]
    push_cast
    ring
  · have hD : ((1 : PowerSeries ℚ) - PowerSeries.X) ^ 4 =
        PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C (-4) * PowerSeries.X ^ 1 +
        PowerSeries.C 6 * PowerSeries.X ^ 2 + PowerSeries.C (-4) * PowerSeries.X ^ 3 +
        PowerSeries.C 1 * PowerSeries.X ^ 4 := by
      simp only [map_one, map_ofNat, map_neg]; ring
    have hN : (1 + PowerSeries.X + 12 * PowerSeries.X ^ 2 - 7 * PowerSeries.X ^ 3
        + 7 * PowerSeries.X ^ 5 - 11 * PowerSeries.X ^ 6 + 5 * PowerSeries.X ^ 7 :
        PowerSeries ℚ) =
        PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C 1 * PowerSeries.X ^ 1 +
        PowerSeries.C 12 * PowerSeries.X ^ 2 + PowerSeries.C (-7) * PowerSeries.X ^ 3 +
        PowerSeries.C 7 * PowerSeries.X ^ 5 + PowerSeries.C (-11) * PowerSeries.X ^ 6 +
        PowerSeries.C 5 * PowerSeries.X ^ 7 := by
      simp only [map_one, map_ofNat, map_neg]; ring
    rw [hD, hN]
    ext n
    simp only [mul_add, map_add, ct2, PowerSeries.coeff_C_mul_X_pow]
    have e0 : (a 0 : ℚ) = 1 := by rw [a00]; norm_num
    have e1 : (a 1 : ℚ) = 5 := by rw [a01]; norm_num
    have e2 : (a 2 : ℚ) = 26 := by rw [a02]; norm_num
    have e3 : (a 3 : ℚ) = 71 := by rw [a03]; norm_num
    have e4 : (a 4 : ℚ) = 147 := by rw [a04]; norm_num
    have e5 : (a 5 : ℚ) = 268 := by have := aq2 1; norm_num at this; exact this
    have e6 : (a 6 : ℚ) = 437 := by have := aq2 2; norm_num at this; exact this
    have e7 : (a 7 : ℚ) = 662 := by have := aq2 3; norm_num at this; exact this
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n
    · simp [e0]
    · simp [e0, e1]; norm_num
    · simp [e0, e1, e2]; norm_num
    · simp [e0, e1, e2, e3]; norm_num
    · simp [e0, e1, e2, e3, e4]; norm_num
    · simp [e1, e2, e3, e4, e5]; norm_num
    · simp [e2, e3, e4, e5, e6]; norm_num
    · simp [e3, e4, e5, e6, e7]; norm_num
    · have f8 := aq2 (n + 4)
      have f7 := aq2 (n + 3)
      have f6 := aq2 (n + 2)
      have f5 := aq2 (n + 1)
      have f4 := aq2 n
      rw [show n + 4 + 4 = n + 8 by ring] at f8
      rw [show n + 3 + 4 = n + 7 by ring] at f7
      rw [show n + 2 + 4 = n + 6 by ring] at f6
      rw [show n + 1 + 4 = n + 5 by ring] at f5
      simp [show n + 8 - 1 = n + 7 by omega, show n + 8 - 2 = n + 6 by omega,
        show n + 8 - 3 = n + 5 by omega, show n + 8 - 4 = n + 4 by omega, f8, f7, f6, f5, f4]
      ring
