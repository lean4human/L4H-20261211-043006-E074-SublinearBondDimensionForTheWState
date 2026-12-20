import Cycle

open Matrix
namespace SublinearW

lemma trace_no_close {p l : ℕ} (hl : 0<l) (L : List (Fin 2))
    (h : ∀ i, run (transitions (p:=p) hl) L i ≠ some i) :
    ((L.map (fun b => stepMatrix (transitions (p:=p) hl b))).prod).trace=0 := by
  rw [word_trace]
  simp [h]

lemma run_zeros_last_one {p l : ℕ} (hl : 0<l) (n : ℕ) (i : Fin (p+l)) :
    run (transitions hl) (List.replicate n 0 ++ [1]) i =
      run (transitions hl) [1] ((zeroStep hl)^[n] i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change run (transitions hl) (List.replicate n 0 ++ [1]) (zeroStep hl i) = _
    rw [ih,Function.iterate_succ_apply]

lemma single_trace_rep {p l n : ℕ} (hl : 0<l) (hp : p+1≤n)
    (hm : n ≡ p+1 [MOD l]) :
    ((List.replicate (n-1) (stepMatrix (transitions (p:=p) hl 0))).prod *
      stepMatrix (transitions hl 1)).trace=1 := by
  let z : Fin (p+l) := ⟨0,by omega⟩
  let k := ((zeroStep hl)^[n-1]) z
  have hkv : p≤k.val := by
    have he := iterate_height hl (n-1) z
    change min k.val p = min (0+(n-1)) p at he
    omega
  have hmk : k.val ≡ p [MOD l] := by
    have hr := run_replicate_zero hl (n-1) z
    have he := (run_cycle_invariants hl _ hr).2
    have hz : ones (List.replicate (n-1) (0 : Fin 2))=0 := by simp [ones]
    have he' : k.val ≡ n-1 [MOD l] := by simpa [z,hz] using he
    exact he'.trans (by simpa using (hm.sub (show 1≤n by omega) (by omega) (Nat.ModEq.refl 1)))
  have hek : k.val=p := by
    have he := (hmk.sub hkv le_rfl (Nat.ModEq.refl p)).eq_of_lt_of_lt
      (show k.val-p<l by have hk := k.isLt; omega) (show p-p<l by omega)
    omega
  have hL :
      ((List.replicate (n-1) (stepMatrix (transitions (p:=p) hl 0))).prod *
        stepMatrix (transitions hl 1)) =
      (((List.replicate (n-1) (0 : Fin 2) ++ [1]).map (fun b => stepMatrix (transitions hl b))).prod) := by simp
  rw [hL,word_trace,Finset.sum_eq_single z]
  · have hr : run (transitions hl) (List.replicate (n-1) (0 : Fin 2) ++ [1]) z = some z := by
      rw [run_zeros_last_one]
      change run (transitions hl) [1] k = some z
      simp [run,transitions,hek,z]
    simp [hr]
  · intro i _ hi
    rw [run_zeros_last_one]
    simp [run,transitions,z,Ne.symm hi]
  · simp

end SublinearW
