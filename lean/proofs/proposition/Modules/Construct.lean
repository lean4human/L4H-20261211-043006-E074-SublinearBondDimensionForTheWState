import Witness
import Mathlib.Analysis.Real.Sqrt

open Matrix
namespace SublinearW

lemma raw_trace {p l n s q : ℕ}
    (hn : 0<n) (hs : s.Prime) (hq : 0<q) (hl : l=s^(n.factorization s+q))
    (hp : p+1≤n) (hm : n ≡ p+1 [MOD l]) (hbig : n < (s^q+1)*(p+1))
    (L : List (Fin 2)) (hL : L.length=n) :
    ((L.map (fun b => stepMatrix (transitions (p:=p) (l:=l) (by rw [hl]; exact Nat.pow_pos hs.pos) b))).prod).trace =
      if ones L=1 then 1 else 0 := by
  have hlp : 0<l := by rw [hl]; exact Nat.pow_pos hs.pos
  let A := fun b => stepMatrix (transitions (p:=p) hlp b)
  by_cases hW : ones L=1
  · rw [ite_eq_left hW]
    obtain ⟨a,b,he⟩ := one_split L hW
    have hsum : a+b=n-1 := by
      have hh := congrArg List.length he
      simp at hh
      omega
    change ((L.map A).prod).trace = 1
    rw [he]
    simp only [List.map_append,List.map_cons,List.map_replicate,List.prod_append,List.prod_cons]
    rw [Matrix.trace_mul_cycle', ← mul_assoc, ← List.prod_append, ← List.replicate_add, Nat.add_comm b a, hsum]
    exact single_trace_rep hlp hp hm
  · rw [ite_eq_right hW]
    apply trace_no_close hlp L
    intro i hi
    obtain ⟨hb,hm'⟩ := closed_invariants hlp L i hi
    rw [hL] at hb hm'
    by_cases hz : ones L=0
    · rw [hz,zero_mul] at hm'
      exact (prime_part_not_dvd n s q hn hs hq) (Nat.modEq_zero_iff_dvd.mp (hl ▸ hm'))
    have hk : 1<ones L := by omega
    have hmod : n ≡ ones L*n [MOD s^(n.factorization s+q)] :=
      hl ▸ hm'.trans (hm.symm.mul_left (ones L))
    have hd := prime_part_mod_cancel n s q (ones L) hn hs (by omega) hmod
    have hle := Nat.le_of_dvd (show 0<ones L-1 by omega) hd
    have hk' : s^q+1 ≤ ones L := by omega
    exact (not_le_of_gt hbig) ((Nat.mul_le_mul_right (p+1) hk').trans hb)

noncomputable def amplitudes {p l n : ℕ} (hl : 0<l) (b : Fin 2) :
    Matrix (Fin (p+l)) (Fin (p+l)) ℂ :=
  (if b=0 then 1 else ((1/Real.sqrt n:ℝ):ℂ)) • stepMatrix (transitions hl b)

lemma scaled_prod {d : ℕ} (A : Fin 2 → Matrix (Fin d) (Fin d) ℂ)
    (c : ℂ) (L : List (Fin 2)) :
    (L.map (fun b => (if b=0 then 1 else c) • A b)).prod =
      c^(ones L) • (L.map A).prod := by
  induction L with
  | nil => simp [ones]
  | cons b L ih =>
    simp only [List.map_cons,List.prod_cons,ih,smul_mul_smul_comm]
    change _ = c^(b.val+ones L) • _
    fin_cases b <;> simp [pow_add]

theorem construction {p l n s q : ℕ}
    (hn : 0<n) (hs : s.Prime) (hq : 0<q) (hl : l=s^(n.factorization s+q))
    (hp : p+1≤n) (hm : n ≡ p+1 [MOD l]) (hbig : n < (s^q+1)*(p+1))
    (w : Fin n → Fin 2) :
    (List.ofFn fun i => amplitudes (p:=p) (l:=l) (n:=n) (by rw [hl]; exact Nat.pow_pos hs.pos) (w i)).prod.trace =
      if ∑ i, (w i).val=1 then ((1/Real.sqrt n:ℝ):ℂ) else 0 := by
  let hlp : 0<l := by rw [hl]; exact Nat.pow_pos hs.pos
  change (List.ofFn (amplitudes (p:=p) (n:=n) hlp ∘ w)).prod.trace=_
  rw [← List.map_ofFn]
  unfold amplitudes
  rw [scaled_prod,trace_smul,raw_trace hn hs hq hl hp hm hbig _ List.length_ofFn,ones_ofFn]
  split_ifs with h
  · simp [h]
  · simp

end SublinearW
