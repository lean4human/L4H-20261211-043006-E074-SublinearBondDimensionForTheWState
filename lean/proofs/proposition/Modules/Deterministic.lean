import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

open Matrix
namespace SublinearW

def stepMatrix {d : ℕ} (f : Fin d → Option (Fin d)) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => if f i = some j then 1 else 0

def run {d : ℕ} (f : Fin 2 → Fin d → Option (Fin d)) :
    List (Fin 2) → Fin d → Option (Fin d)
  | [], i => some i
  | b :: L, i => (f b i).bind (run f L)

def ones (L : List (Fin 2)) : ℕ := (L.map Fin.val).sum

lemma step_mul {d : ℕ} (f : Fin d → Option (Fin d))
    (M : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    (stepMatrix f*M) i j = ((f i).map (fun k => M k j)).getD 0 := by
  cases h : f i with
  | none => simp [Matrix.mul_apply,stepMatrix,h]
  | some k => simp [Matrix.mul_apply,stepMatrix,h,Finset.sum_ite_eq]

lemma word_matrix {d : ℕ} (f : Fin 2 → Fin d → Option (Fin d))
    (L : List (Fin 2)) :
    (L.map (fun b => stepMatrix (f b))).prod = stepMatrix (run f L) := by
  induction L with
  | nil =>
    ext i j
    simp [stepMatrix,run,Matrix.one_apply]
  | cons b L ih =>
    simp only [List.map_cons,List.prod_cons,ih]
    ext i j
    rw [step_mul]
    cases h : f b i <;> simp [stepMatrix,run,h]

lemma word_trace {d : ℕ} (f : Fin 2 → Fin d → Option (Fin d))
    (L : List (Fin 2)) :
    ((L.map (fun b => stepMatrix (f b))).prod).trace =
      ∑ i : Fin d, if run f L i = some i then 1 else 0 := by
  rw [word_matrix]
  rfl

lemma ones_ofFn {n : ℕ} (w : Fin n → Fin 2) :
    ones (List.ofFn w) = ∑ i, (w i).val := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    change (w 0).val + ones (List.ofFn (fun i => w i.succ)) = _
    rw [ih]

lemma ones_le_length (L : List (Fin 2)) : ones L ≤ L.length := by
  induction L with
  | nil => simp [ones]
  | cons b L ih =>
    change b.val + ones L ≤ L.length+1
    omega

lemma zeros_replicate (L : List (Fin 2)) (h : ones L=0) : L=List.replicate L.length 0 := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    change b.val + ones L = 0 at h
    have hb : b=0 := Fin.ext (by simpa using (show b.val=0 by omega))
    have hL : ones L=0 := by omega
    simpa [hb, List.replicate_succ] using congrArg (List.cons (0:Fin 2)) (ih hL)

lemma one_split (L : List (Fin 2)) (h : ones L=1) :
    ∃ a b : ℕ, L=List.replicate a 0 ++ 1 :: List.replicate b 0 := by
  induction L with
  | nil => simp [ones] at h
  | cons x L ih =>
    change x.val + ones L = 1 at h
    fin_cases x
    · have hL : ones L=1 := by simpa using h
      obtain ⟨a,b,hb⟩ := ih hL
      exact ⟨a+1,b,by simp [hb,List.replicate_succ]⟩
    · have hL : ones L=0 := by simpa using h
      exact ⟨0,L.length,by simpa using congrArg (List.cons (1:Fin 2)) (zeros_replicate L hL)⟩

end SublinearW
