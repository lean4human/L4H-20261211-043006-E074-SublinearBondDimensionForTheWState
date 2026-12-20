import Construct
import Mathlib.NumberTheory.Bertrand

namespace SublinearW

/-- A cycle length of order `√n` that shares no prime factor with the word length. -/
lemma prime_cycle_length (n : ℕ) (hn : 1 ≤ n) :
    ∃ l : ℕ, l.Prime ∧ n.sqrt < l ∧ l ≤ 4 * n.sqrt ∧ ¬ l ∣ n := by
  let u := n.sqrt
  have hu : 0 < u := Nat.le_sqrt.mpr (by simpa using hn : 1 * 1 ≤ n)
  obtain ⟨p, hp, hup, hpu⟩ := Nat.exists_prime_lt_and_le_two_mul u hu.ne'
  obtain ⟨q, hq, hpq, hqp⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hqmax : q ≤ 4 * u := by
    calc
      q ≤ 2 * p := hqp
      _ ≤ 2 * (2 * u) := Nat.mul_le_mul_left 2 hpu
      _ = 4 * u := by ring
  by_cases hd : p ∣ n
  · refine ⟨q, hq, hup.trans hpq, hqmax, ?_⟩
    intro hqd
    have hcop := Nat.coprime_pow_primes 1 1 hp hq hpq.ne
    simp only [pow_one] at hcop
    have hpqn := Nat.le_of_dvd hn (hcop.mul_dvd_of_dvd_of_dvd hd hqd)
    have hmul : (u + 1) * (u + 1) ≤ p * q :=
      Nat.mul_le_mul (Nat.succ_le_of_lt hup) (Nat.succ_le_of_lt (hup.trans hpq))
    exact (not_le_of_gt (Nat.lt_succ_sqrt n)) (hmul.trans hpqn)
  · exact ⟨p, hp, hup, (Nat.le_of_lt hpq).trans hqmax, hd⟩

/-- Every positive length has an exact periodic TI representation of
the W state with bond dimension at most nine times the integer square root. -/
theorem sqrt_upper (n : ℕ) (hn : 1 ≤ n) :
    ∃ (d : ℕ) (A : Fin 2 → Matrix (Fin d) (Fin d) ℂ),
      1 ≤ d ∧ d ≤ 9 * n.sqrt ∧ ∀ w : Fin n → Fin 2,
        (List.ofFn fun i => A (w i)).prod.trace =
          if ∑ i, (w i).val = 1 then ((1 / Real.sqrt n : ℝ) : ℂ) else 0 := by
  let u := n.sqrt
  obtain ⟨l, hl, hul, hlu, hld⟩ := prime_cycle_length n hn
  obtain ⟨t', ht'mod, ht'min, ht'max⟩ := pick_length n (l+1) l hl.pos
  let t := min t' n
  have htn : t ≤ n := min_le_right _ _
  have htmod : n ≡ t [MOD l] := by
    rcases le_total t' n with h | h
    · simpa [t, min_eq_left h] using ht'mod
    · change n ≡ min t' n [MOD l]
      rw [min_eq_right h]
  have htmin : n / (l + 1) < t :=
    lt_min ht'min (Nat.div_lt_self (by omega) (by have := hl.pos; omega))
  have htmax : t ≤ n / (l + 1) + l := (min_le_left _ _).trans ht'max
  have hquot : n / (l + 1) ≤ u := by
    have hleft : n < (u + 1) * (u + 1) := Nat.lt_succ_sqrt n
    have hright : (u + 1) * (u + 1) ≤ (u + 1) * (l + 1) :=
      Nat.mul_le_mul_left (u + 1) (by omega)
    have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < l + 1)).mpr (hleft.trans_le hright)
    omega
  have hts : t ≤ 5 * u := by omega
  have htpos : 0 < t := lt_of_le_of_lt (Nat.zero_le _) htmin
  let p := t - 1
  have hp : p + 1 = t := by dsimp [p]; omega
  have hlarge : n < (l + 1) * t := by
    simpa only [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul (by omega : 0 < l + 1)).mp htmin
  have hfac : l = l ^ (n.factorization l + 1) := by
    simp [Nat.factorization_eq_zero_of_not_dvd hld]
  refine ⟨p + l, amplitudes (n := n) hl.pos, by omega, by dsimp [p]; omega, ?_⟩
  apply construction (s := l) (q := 1) (by omega) hl (by decide) hfac
  · rw [hp]
    exact htn
  · rwa [hp]
  · simpa [hp] using hlarge

theorem sqrt_upper_real (n : ℕ) (hn : 1 ≤ n) :
    ∃ (d : ℕ) (A : Fin 2 → Matrix (Fin d) (Fin d) ℂ),
      1 ≤ d ∧ (d : ℝ) ≤ 9 * Real.sqrt n ∧ ∀ w : Fin n → Fin 2,
        (List.ofFn fun i => A (w i)).prod.trace =
          if ∑ i, (w i).val=1 then ((1 / Real.sqrt n : ℝ) : ℂ) else 0 := by
  obtain ⟨d, A, hd, hbound, hA⟩ := sqrt_upper n hn
  refine ⟨d, A, hd, ?_, hA⟩
  exact (by exact_mod_cast hbound : (d : ℝ) ≤ 9 * (n.sqrt : ℝ)).trans
    (mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num))

end SublinearW
