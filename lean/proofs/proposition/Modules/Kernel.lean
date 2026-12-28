import Target
import Mathlib
namespace Weighted
open Finset Matrix
variable {N : ℕ}

def weight (f : ℕ → ℤ) (n j : ℕ) := f j * (Nat.choose n j : ℤ) * (-1 : ℤ)^j

def A (f : ℕ → ℤ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun r c => if c < r then weight f (r.val+1) (r.val-c.val+1) else 0

def B (T : ℕ → ℕ → ℤ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun r c => if c ≤ r then T (r.val+1) (c.val+1) else 0

lemma neg (f : ℕ → ℤ) (k j : ℕ) (hj : 2 ≤ j) :
    f j * Ring.choose (-(k : ℤ)) j = weight f (k+j-1) j := by
  rw [Ring.choose_neg,← Nat.cast_add,show (↑(k+j) : ℤ) - 1 = ↑(k+j-1) by omega,
    Ring.choose_natCast]
  change f j * ((Int.negOnePow j : ℤ) * _) = _
  rw [Int.coe_negOnePow_natCast]
  unfold weight
  ring

lemma rows (f : ℕ → ℤ) (T : ℕ → ℕ → ℤ) (h : weightedTriangleRows f T)
    (r c : Fin N) (lt : c < r) :
    (B T * A f : Matrix (Fin N) (Fin N) ℤ) r c = T (r.val+1) (c.val+1) := by
  have cr : c.val < r.val := lt
  rw [h.2 _ _ (by omega) (by omega), Matrix.mul_apply]
  let s := univ.filter fun i : Fin N => c < i ∧ i ≤ r
  rw [← sum_subset (show s ⊆ univ from subset_univ _) (by
    intro i _ hi
    simp only [s,mem_filter,mem_univ,true_and] at hi
    by_cases l : c < i
    · simp [A,B,show ¬ i ≤ r from fun t => hi ⟨l,t⟩]
    · simp [A,l])]
  refine sum_bij (fun i _ => i.val-c.val+1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [s,mem_filter,Fin.lt_def,Fin.le_def] at hi
    rw [mem_Icc]
    omega
  · intro i hi j hj e
    simp only [s,mem_filter,Fin.lt_def,Fin.le_def] at hi hj
    apply Fin.ext
    omega
  · intro j hj
    rw [mem_Icc] at hj
    refine ⟨⟨c.val+j-1,by omega⟩,?_,?_⟩
    · simp only [s,mem_filter,mem_univ,true_and,Fin.lt_def,Fin.le_def]
      omega
    · dsimp
      omega
  · intro i hi
    obtain ⟨l,u⟩ := (mem_filter.mp hi).2
    have ci : c.val < i.val := l
    simp only [A,B,of_apply,ite_eq_left l,ite_eq_left u]
    rw [neg _ _ _ (by omega),show c.val+1+(i.val-c.val+1)-1 = i.val+1 by omega,
      mul_comm]
end Weighted
