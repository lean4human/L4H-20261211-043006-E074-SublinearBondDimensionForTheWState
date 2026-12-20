import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace SublinearW

lemma small_prime_part (n : ℕ) (hn : 0 < n) :
    ∃ s : ℕ, (s=2 ∨ s=3) ∧ s.Prime ∧
      (s^n.factorization s)^2 ≤ n := by
  have h2 := Nat.prime_two
  have h3 := Nat.prime_three
  let a := 2^n.factorization 2
  let b := 3^n.factorization 3
  have ha : a∣n := (h2.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
  have hb : b∣n := (h3.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
  have hc : a.Coprime b := Nat.coprime_pow_primes _ _ h2 h3 (by decide)
  have hab := Nat.le_of_dvd hn (hc.mul_dvd_of_dvd_of_dvd ha hb)
  by_cases h : a≤b
  · exact ⟨2, .inl rfl,h2, (by simpa [pow_two] using (Nat.mul_le_mul_left a h).trans hab)⟩
  · exact ⟨3, .inr rfl,h3, (by simpa [pow_two,Nat.mul_comm] using (Nat.mul_le_mul_left b (le_of_not_ge h)).trans (by rwa [Nat.mul_comm b a]))⟩

lemma prime_part_cancel (n s q k : ℕ) (hn : 0<n) (hs : s.Prime)
    (_hk : 1≤k) (h : s^(n.factorization s+q) ∣ n*(k-1)) :
    s^q ∣ k-1 := by
  rcases eq_or_ne (k-1) 0 with he | he
  · rw [he]
    exact dvd_zero _
  have hle := (hs.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hn.ne' he)).mp h
  rw [Nat.factorization_mul hn.ne' he, Finsupp.add_apply] at hle
  exact (hs.pow_dvd_iff_le_factorization he).mpr (Nat.le_of_add_le_add_left hle)

lemma prime_part_mod_cancel (n s q k : ℕ) (hn : 0<n) (hs : s.Prime)
    (hk : 1≤k) (h : n ≡ k*n [MOD s^(n.factorization s+q)]) :
    s^q ∣ k-1 := by
  apply prime_part_cancel n s q k hn hs hk
  have hle : n ≤ k*n := by simpa using Nat.mul_le_mul_right n hk
  have hd := (Nat.modEq_iff_dvd' hle).mp h
  have he : k*n-n=n*(k-1) := by rw [Nat.mul_comm n (k-1),Nat.sub_mul,one_mul]
  rwa [he] at hd

lemma prime_part_not_dvd (n s q : ℕ) (hn : 0<n) (hs : s.Prime) (hq : 0<q) :
    ¬ s^(n.factorization s+q) ∣ n := by
  rw [hs.pow_dvd_iff_le_factorization hn.ne']
  omega

end SublinearW

namespace SublinearW

lemma pick_length (n m l : ℕ) (hl : 0<l) :
    ∃ t : ℕ, n ≡ t [MOD l] ∧ n/m<t ∧ t≤n/m+l := by
  let u := n/m
  let v := u-u%l
  have hd : l∣v := Nat.dvd_sub_mod u
  have hva : v ≡ 0 [MOD l] := Nat.modEq_zero_iff_dvd.mpr hd
  have hb : u%l ≤ u := Nat.mod_le _ _
  have hc : u%l<l := Nat.mod_lt _ hl
  have hn : n%l<l := Nat.mod_lt _ hl
  have ht : v + n%l ≡ n [MOD l] := by
    have h := hva.add (Nat.mod_modEq n l)
    simpa using h
  by_cases h : n%l ≤ u%l
  · refine ⟨v+n%l+l,?_ ,?_,?_⟩
    · simpa using (ht.add (Nat.modEq_zero_iff_dvd.mpr (dvd_refl l))).symm
    · change u < v+n%l+l
      omega
    · change v+n%l+l ≤ u+l
      omega
  · refine ⟨v+n%l,ht.symm,?_,?_⟩
    · change u < v+n%l
      omega
    · change v+n%l ≤ u+l
      omega

end SublinearW
