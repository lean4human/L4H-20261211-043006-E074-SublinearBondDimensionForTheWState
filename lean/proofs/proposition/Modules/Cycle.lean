import Deterministic
import NumberTheory

open Matrix
namespace SublinearW

def zeroStep {p l : ℕ} (hl : 0 < l) (i : Fin (p+l)) : Fin (p+l) :=
  if h : i.val+1 < p+l then ⟨i.val+1,h⟩ else ⟨p,by omega⟩

def transitions {p l : ℕ} (hl : 0 < l) (b : Fin 2) (i : Fin (p+l)) : Option (Fin (p+l)) :=
  if b=0 then some (zeroStep hl i) else
    if i.val=p then some ⟨0,by omega⟩ else none

lemma zeroStep_height {p l : ℕ} (hl : 0 < l) (i : Fin (p+l)) :
    min (zeroStep hl i).val p = min (i.val+1) p := by
  unfold zeroStep
  split
  · rfl
  · have hi := i.isLt
    simp
    omega

lemma zeroStep_mod {p l : ℕ} (hl : 0 < l) (i : Fin (p+l)) :
    (zeroStep hl i).val ≡ i.val+1 [MOD l] := by
  unfold zeroStep
  split
  · rfl
  · have hi := i.isLt
    have he : i.val+1 = p+l := by omega
    change p ≡ i.val+1 [MOD l]
    rw [he]
    simp [Nat.ModEq]

lemma run_cycle_invariants {p l : ℕ} (hl : 0 < l) (L : List (Fin 2))
    {i j : Fin (p+l)} (h : run (transitions hl) L i = some j) :
    min j.val p + ones L*(p+1) ≤ min i.val p + L.length ∧
      j.val + ones L*(p+1) ≡ i.val + L.length [MOD l] := by
  induction L generalizing i with
  | nil =>
    have hij : i=j := Option.some.inj h
    subst j
    simp [ones, Nat.ModEq]
  | cons b L ih =>
    fin_cases b
    · change run (transitions hl) L (zeroStep hl i)=some j at h
      obtain ⟨hH,hM⟩ := ih h
      have h0 := zeroStep_height hl i
      have h1 := zeroStep_mod hl i
      change min j.val p + (0 + ones L)*(p+1) ≤ min i.val p + (L.length+1) ∧
        j.val + (0 + ones L)*(p+1) ≡ i.val + (L.length+1) [MOD l]
      simp only [zero_add]
      constructor
      · rw [h0] at hH
        omega
      · exact hM.trans (by simpa [Nat.add_assoc, Nat.add_left_comm,Nat.add_comm] using h1.add_right L.length)
    · have hi : i.val=p := by
        by_contra hn
        simp [run,transitions,hn] at h
      let z : Fin (p+l) := ⟨0,by omega⟩
      have h' : run (transitions hl) L z=some j := by simpa [run,transitions,hi,z] using h
      obtain ⟨hH,hM⟩ := ih h'
      change min j.val p + (1 + ones L)*(p+1) ≤ min i.val p + (L.length+1) ∧
        j.val + (1 + ones L)*(p+1) ≡ i.val + (L.length+1) [MOD l]
      have hz : z.val=0 := rfl
      rw [hz, Nat.zero_add] at hM
      rw [hi,Nat.min_self,Nat.add_mul,one_mul]
      constructor
      · rw [hz,Nat.zero_min,Nat.zero_add] at hH
        omega
      · simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hM.add_right (p+1)

lemma closed_invariants {p l : ℕ} (hl : 0 < l) (L : List (Fin 2))
    (i : Fin (p+l)) (h : run (transitions hl) L i = some i) :
    ones L*(p+1) ≤ L.length ∧ L.length ≡ ones L*(p+1) [MOD l] := by
  obtain ⟨ha,hb⟩ := run_cycle_invariants hl L h
  exact ⟨Nat.le_of_add_le_add_left ha, (Nat.ModEq.add_left_cancel' i.val hb).symm⟩

lemma run_replicate_zero {p l : ℕ} (hl : 0<l) (n : ℕ) (i : Fin (p+l)) :
    run (transitions hl) (List.replicate n 0) i = some ((zeroStep hl)^[n] i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change run (transitions hl) (List.replicate n 0) (zeroStep hl i) = _
    rw [ih, Function.iterate_succ_apply]

lemma iterate_height {p l : ℕ} (hl : 0<l) (n : ℕ) (i : Fin (p+l)) :
    min (((zeroStep hl)^[n]) i).val p = min (i.val+n) p := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',zeroStep_height]
    have h := ih i
    omega

end SublinearW
