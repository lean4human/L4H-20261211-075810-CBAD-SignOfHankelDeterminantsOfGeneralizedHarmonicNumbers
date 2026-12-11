import Mathlib

-- Corollary (harmonic): h_j = ∑_{k=1}^{j} k^{-α} (real power), h_0 = 0 (empty sum).
noncomputable def harmH (α : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 j, (k : ℝ) ^ (-α)

def wishpool_target_prop : Prop :=
  ∀ α : ℝ, 0 < α → ∀ n : ℕ, 1 ≤ n →
    0 < (-1 : ℝ) ^ n * (Matrix.of fun i j : Fin (n + 1) => harmH α (i.val + j.val)).det
