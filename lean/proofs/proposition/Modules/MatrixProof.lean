import Kernel
namespace Weighted
open Matrix Finset
variable {N : ℕ}

lemma reverse (f : ℕ → ℤ) (T : ℕ → ℕ → ℤ) (h : weightedTriangleRows f T) :
    (1 - A f : Matrix (Fin N) (Fin N) ℤ) * B T = 1 := by
  apply mul_eq_one_comm.mp
  rw [mul_sub,mul_one]
  ext r c
  rw [Matrix.sub_apply,Matrix.one_apply]
  by_cases l : c < r
  · rw [rows f T h r c l]
    simp [B,l.le,l.ne.symm]
  · have e : (B T * A f : Matrix (Fin N) (Fin N) ℤ) r c = 0 := by
      rw [Matrix.mul_apply]
      apply sum_eq_zero
      intro i _
      by_cases ci : c < i
      · have ir : ¬ i ≤ r := fun t => l (ci.trans_le t)
        simp [B,ir]
      · simp [A,ci]
    rw [e,sub_zero]
    by_cases eq : r = c
    · subst r
      simp [B,h.1]
    · have u : ¬ c ≤ r := fun t => eq (le_antisymm (le_of_not_gt l) t)
      simp [B,u,eq]

lemma cols (f : ℕ → ℤ) (T : ℕ → ℕ → ℤ) (h : weightedTriangleRows f T)
    (r c : Fin N) (lt : c < r) :
    T (r.val+1) (c.val+1) =
      ∑ j ∈ Icc 2 (r.val+1-(c.val+1)+1),
        f j * (Nat.choose (r.val+1) j : ℤ) * T (r.val+1-j+1) (c.val+1) * (-1 : ℤ)^j := by
  have cr : c.val < r.val := lt
  have e := reverse (N := N) f T h
  rw [sub_mul,one_mul] at e
  have t := congrArg (fun M : Matrix (Fin N) (Fin N) ℤ => M r c) e
  simp only [Matrix.sub_apply,Matrix.one_apply,ite_eq_right lt.ne.symm,sub_eq_zero] at t
  rw [show T (r.val+1) (c.val+1) = (A f * B T : Matrix (Fin N) (Fin N) ℤ) r c by simpa [B,lt.le] using t,
    Matrix.mul_apply]
  let s := univ.filter fun i : Fin N => i < r ∧ c ≤ i
  rw [← sum_subset (show s ⊆ univ from subset_univ _) (by
    intro i _ hi
    simp only [s,mem_filter,mem_univ,true_and] at hi
    by_cases l : i < r
    · simp [B,show ¬ c ≤ i from fun v => hi ⟨l,v⟩]
    · simp [A,l])]
  refine sum_bij (fun i _ => r.val-i.val+1) ?_ ?_ ?_ ?_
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
    refine ⟨⟨r.val+1-j,by omega⟩,?_,?_⟩
    · simp only [s,mem_filter,mem_univ,true_and,Fin.lt_def,Fin.le_def]
      omega
    · dsimp
      omega
  · intro i hi
    obtain ⟨l,u⟩ := (mem_filter.mp hi).2
    have ir : i.val < r.val := l
    simp only [A,B,of_apply,ite_eq_left l,ite_eq_left u,weight]
    rw [show r.val+1-(r.val-i.val+1)+1 = i.val+1 by omega]
    ring
end Weighted
