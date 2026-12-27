import Target
import MatrixProof
theorem wishpool_solution : wishpool_target_prop := by
  intro f T h n k hk lt
  obtain _ | n := n
  · omega
  obtain _ | k := k
  · omega
  exact Weighted.cols f T h (⟨n,by omega⟩ : Fin (n+1)) ⟨k,by omega⟩ (show k < n by omega)
