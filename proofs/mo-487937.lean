import OMAStatements.S_mo_487937

-- Original formalization: @marcusbuffett.
-- The coefficient sequence in n for degree m has series X^m/(1-X)^(2*m+1).
-- Multiplication by (1-X)^(-2) accounts for the weights j+1 in the recurrence.
open Polynomial OMA.S_mo_487937

private noncomputable def series (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.X ^ m * (PowerSeries.invOneSubPow ℤ (2 * m + 1)).val

private lemma series_coeff (m n : ℕ) :
    PowerSeries.coeff n (series m) = ((n + m).choose (2 * m) : ℤ) := by
  rw [series, PowerSeries.coeff_X_pow_mul', PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
  split_ifs with h
  · rw [PowerSeries.coeff_mk, show 2 * m + (n - m) = n + m by omega]
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

private lemma recurrence (m i : ℕ) :
    (∑ j ∈ Finset.range (i + 1), ((j : ℤ) + 1) * ((i - j + m).choose (2 * m) : ℤ)) =
      ((i + 1 + (m + 1)).choose (2 * (m + 1)) : ℤ) := by
  have he : series (m + 1) = PowerSeries.X *
      ((PowerSeries.invOneSubPow ℤ 2).val * series m) := by
    rw [series, series, show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by omega,
      PowerSeries.invOneSubPow_add, Units.val_mul, pow_succ]
    ac_rfl
  rw [← series_coeff, he, ← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul',
    if_pos (Nat.le_add_left 1 i), Nat.add_sub_cancel, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
  simp [series_coeff, add_comm 1]

theorem OMA.solution : type_of% @OMA.S_mo_487937.main := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k
    rcases n with _ | i
    · rcases k with _ | k
      · simp [rho]
      · rw [rho, coeff_one, Nat.choose_eq_zero_of_lt (by omega)]
        simp
    · rw [rho, Fin.sum_univ_eq_sum_range (fun j => C ((j : ℤ) + 1) * X * rho (i - j))]
      rcases k with _ | m
      · simp [mul_assoc]
      · simp only [coeff_add, coeff_one, finsetSum_coeff, mul_assoc, coeff_C_mul, coeff_X_mul,
          if_neg (Nat.succ_ne_zero m), zero_add]
        rw [← recurrence]
        exact Finset.sum_congr rfl fun j _ => by rw [ih (i - j) (by omega)]
