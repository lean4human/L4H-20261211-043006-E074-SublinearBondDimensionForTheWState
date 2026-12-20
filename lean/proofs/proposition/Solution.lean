import Target
import SqrtUpper

open SublinearW

theorem wishpool_solution : wishpool_target_prop := by
  intro ε hε
  obtain ⟨B, hB⟩ := exists_nat_gt (9 / ε)
  have hBpos : 0 < B := by
    have h : 0 < 9 / ε := by positivity
    exact_mod_cast h.trans hB
  have hBε : 9 ≤ (B : ℝ) * ε := ((div_lt_iff₀ hε).mp hB).le
  refine ⟨B ^ 2, Nat.succ_le_of_lt (pow_pos hBpos 2), ?_⟩
  intro n hn
  have hnpos : 1 ≤ n := (Nat.succ_le_of_lt (pow_pos hBpos 2)).trans hn
  have hBn : (B : ℝ) ≤ Real.sqrt n := by
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast hn)
  have hεsqrt : 9 ≤ Real.sqrt n * ε :=
    hBε.trans (mul_le_mul_of_nonneg_right hBn hε.le)
  have h := mul_le_mul_of_nonneg_right hεsqrt (Real.sqrt_nonneg n)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
  obtain ⟨d, A, hd, hbound, hA⟩ := sqrt_upper_real n hnpos
  exact ⟨d, hd, hbound.trans (by nlinarith only [h, congrArg (ε * ·) hsq]), A, hA⟩
