import Mathlib

def wishpool_target_prop : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ n : ℕ, N ≤ n →
        ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ ε * (n : ℝ) ∧
          ∃ A : Fin 2 → Matrix (Fin d) (Fin d) ℂ,
            ∀ w : Fin n → Fin 2,
              Matrix.trace (List.ofFn fun i => A (w i)).prod =
                if ∑ i, (w i : ℕ) = 1 then ((1 / Real.sqrt n : ℝ) : ℂ) else 0
