import Target

open MeasureTheory Set
open scoped BigOperators

private noncomputable def laplace (α r t : ℝ) : ℝ :=
  t ^ (α - 1) * Real.exp (-(r * t)) / Real.Gamma α

private theorem laplace_int {α r : ℝ} (ha : 0 < α) (hr : 0 < r) :
    IntegrableOn (laplace α r) (Ioi 0) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := α - 1)
    (by linarith : -1 < α - 1) (by norm_num) hr
  unfold laplace
  change Integrable (fun t : ℝ => t ^ (α - 1) * Real.exp (-(r * t)) / Real.Gamma α) _
  simpa only [Real.rpow_one, neg_mul] using hi.div_const (Real.Gamma α)

private theorem laplace_value {α r : ℝ} (ha : 0 < α) (hr : 0 < r) :
    (∫ t in Ioi (0 : ℝ), laplace α r t) = r ^ (-α) := by
  simp only [laplace, integral_div]
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr, mul_div_cancel_right₀ _
    (Real.Gamma_pos_of_pos ha).ne', one_div, Real.inv_rpow hr.le, Real.rpow_neg hr.le]

private theorem harm_next (α : ℝ) (j : ℕ) :
    harmH α (j + 1) - harmH α j = (j + 1 : ℝ) ^ (-α) := by
  have hi : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold harmH
  rw [hi, Finset.sum_insert (by simp)]
  push_cast
  ring

private noncomputable def gram (α : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ((i.val + j.val + 1 : ℕ) : ℝ) ^ (-α) -
    ((i.val + j.val + 2 : ℕ) : ℝ) ^ (-α)

private noncomputable def weight (α t : ℝ) : ℝ :=
  t ^ (α - 1) * Real.exp (-t) * (1 - Real.exp (-t)) / Real.Gamma α

private theorem weight_pos {α t : ℝ} (ha : 0 < α) (ht : 0 < t) : 0 < weight α t := by
  unfold weight
  have he : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  exact div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _))
    (sub_pos.mpr he)) (Real.Gamma_pos_of_pos ha)

private theorem gram_integrand (α t : ℝ) (i j : ℕ) :
    laplace α (i + j + 1) t - laplace α (i + j + 2) t =
      weight α t * Real.exp (-t) ^ i * Real.exp (-t) ^ j := by
  simp only [laplace, weight, ← Real.exp_nat_mul]
  rw [show -((i + j + 1 : ℝ) * t) = -t + (i : ℝ) * -t + (j : ℝ) * -t by ring,
    show -((i + j + 2 : ℝ) * t) = -t + (i : ℝ) * -t + (j : ℝ) * -t + -t by ring]
  simp only [Real.exp_add]
  ring

private theorem gram_int {α : ℝ} (ha : 0 < α) (n : ℕ) (i j : Fin n) :
    IntegrableOn (fun t => weight α t * Real.exp (-t) ^ i.val *
      Real.exp (-t) ^ j.val) (Ioi 0) := by
  simp_rw [← gram_integrand]
  exact (laplace_int ha (by positivity : 0 < (i.val : ℝ) + j.val + 1)).sub
    (laplace_int ha (by positivity : 0 < (i.val : ℝ) + j.val + 2))

private theorem gram_value {α : ℝ} (ha : 0 < α) (n : ℕ) (i j : Fin n) :
    gram α n i j = ∫ t in Ioi (0 : ℝ), weight α t * Real.exp (-t) ^ i.val *
      Real.exp (-t) ^ j.val := by
  simp_rw [← gram_integrand]
  rw [integral_sub (laplace_int ha (by positivity : 0 < (i.val : ℝ) + j.val + 1))
    (laplace_int ha (by positivity : 0 < (i.val : ℝ) + j.val + 2))]
  rw [laplace_value ha (by positivity), laplace_value ha (by positivity)]
  simp [gram]

private theorem polynomial_nonzero {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ∑ i : Fin n, v i * Real.exp (-t) ^ i.val ≠ 0 := by
  let P : Polynomial ℝ := ∑ i : Fin n, Polynomial.monomial i.val (v i)
  have hP : P ≠ 0 := by
    intro h
    apply hv
    funext j
    have he := congrArg (fun p : Polynomial ℝ => p.coeff j.val) h
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_zero] at he
    rw [Finset.sum_eq_single j] at he
    · simpa using he
    · intro i _ hij
      simp [show (i : ℕ) ≠ (j : ℕ) from fun h => hij (Fin.ext h)]
    · simp
  have hw : ∃ x ∈ Ioo (0 : ℝ) 1, P.eval x ≠ 0 := by
    by_contra! h
    exact hP (Polynomial.eq_zero_of_infinite_isRoot P
      ((Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).mono h))
  obtain ⟨x, hx, hPx⟩ := hw
  refine ⟨-Real.log x, neg_pos.mpr (Real.log_neg hx.1 hx.2), ?_⟩
  rw [neg_neg, Real.exp_log hx.1]
  simpa [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_comm] using hPx

private theorem gram_posDef {α : ℝ} (ha : 0 < α) (n : ℕ) : (gram α n).PosDef := by
  classical
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    simp [Matrix.conjTranspose_apply, gram, add_comm]
  · intro v hv
    let g (t : ℝ) := ∑ i : Fin n, v i * Real.exp (-t) ^ i.val
    let f (t : ℝ) := weight α t * g t ^ 2
    have hpoint (t : ℝ) :
        f t = ∑ i : Fin n, ∑ j : Fin n, (v i * v j) *
          (weight α t * Real.exp (-t) ^ i.val * Real.exp (-t) ^ j.val) := by
      simp only [f, g, pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hfun : f = fun t => ∑ i : Fin n, ∑ j : Fin n, (v i * v j) *
          (weight α t * Real.exp (-t) ^ i.val * Real.exp (-t) ^ j.val) := funext hpoint
    have hf : IntegrableOn f (Ioi 0) := by
      rw [hfun]
      exact integrable_finsetSum _ fun i _ =>
        integrable_finsetSum _ fun j _ => (gram_int ha n i j).const_mul _
    have hgCont : Continuous g := by unfold g; fun_prop
    have hpow : ContinuousOn (fun t : ℝ => t ^ (α - 1)) (Ioi 0) := by
      intro t ht
      exact (continuousAt_id.rpow_const (Or.inl (ne_of_gt ht))).continuousWithinAt
    have hweight : ContinuousOn (weight α) (Ioi 0) :=
      ((hpow.mul (by fun_prop : ContinuousOn (fun t : ℝ => Real.exp (-t)) _)).mul
        (by fun_prop : ContinuousOn (fun t : ℝ => 1 - Real.exp (-t)) _)).div_const _
    have hcont : ContinuousOn f (Ioi 0) := hweight.mul (hgCont.continuousOn.pow 2)
    obtain ⟨t, ht, hgt⟩ := polynomial_nonzero v hv
    have hpos : 0 < f t := mul_pos (weight_pos ha ht) (sq_pos_of_ne_zero hgt)
    have hs : IsOpen (Function.support f ∩ Ioi (0 : ℝ)) := by
      change IsOpen (f ⁻¹' {x : ℝ | x ≠ 0} ∩ Ioi (0 : ℝ))
      rw [Set.inter_comm]
      apply hcont.isOpen_inter_preimage isOpen_Ioi
      exact isOpen_ne
    have hposInt : 0 < ∫ t in Ioi (0 : ℝ), f t := by
      apply (setIntegral_pos_iff_support_of_nonneg_ae ?_ hf).mpr
      · exact hs.measure_pos volume ⟨t, hpos.ne', ht⟩
      · exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
          mul_nonneg (weight_pos ha ht).le (sq_nonneg _)
    have he : dotProduct (star v) ((gram α n).mulVec v) = ∫ t in Ioi (0 : ℝ), f t := by
      simp_rw [hfun, integral_finsetSum _ (fun i _ => integrable_finsetSum _
        (fun j _ => (gram_int ha n i j).const_mul _))]
      simp_rw [integral_finsetSum _ (fun j _ => (gram_int ha n _ j).const_mul _),
        integral_const_mul, ← gram_value ha]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rwa [he]

private def diffMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => (if i = j then 1 else 0) -
    Fin.cases 0 (fun b => if b.castSucc = j then 1 else 0) i

private theorem diff_det (n : ℕ) : (diffMatrix n).det = 1 := by
  have htri : (diffMatrix n).IsLowerTriangular := by
    intro i j hij
    have hj : i < j := hij
    induction i using Fin.cases with
    | zero =>
      simp [diffMatrix, hj.ne]
    | succ i =>
      have hh : i.castSucc ≠ j := by
        intro h
        have he := congrArg Fin.val h
        change i.val + 1 < j.val at hj
        simp at he
        omega
      simp [diffMatrix, hj.ne, hh]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  apply Finset.prod_eq_one
  intro i _
  induction i using Fin.cases with
  | zero => simp [diffMatrix]
  | succ i =>
    have hh : i.castSucc ≠ i.succ := by
      intro h
      have := congrArg Fin.val h
      simp at this
    simp [diffMatrix, hh]

private theorem diff_left_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (j : Fin (n + 1)) : (diffMatrix n * A) 0 j = A 0 j := by
  simp [Matrix.mul_apply, diffMatrix, ite_mul]

private theorem diff_left_succ {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin n) (j : Fin (n + 1)) : (diffMatrix n * A) i.succ j =
      A i.succ j - A i.castSucc j := by
  simp [Matrix.mul_apply, diffMatrix, sub_mul, Finset.sum_sub_distrib, ite_mul]

private theorem diff_right_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) : (A * (diffMatrix n).transpose) i 0 = A i 0 := by
  simp [Matrix.mul_apply, diffMatrix, mul_ite]

private theorem diff_right_succ {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i : Fin (n + 1)) (j : Fin n) : (A * (diffMatrix n).transpose) i j.succ =
      A i j.succ - A i j.castSucc := by
  simp [Matrix.mul_apply, diffMatrix, mul_sub, Finset.sum_sub_distrib, mul_ite]

private noncomputable def unitRow {n : ℕ} (v : Fin n → ℝ) : Matrix PUnit (Fin n) ℝ :=
  fun _ i => v i

private theorem border_sign {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef)
    (v : Fin n → ℝ) (hv : v ≠ 0) :
    0 < (-1 : ℝ) ^ n * (Matrix.fromBlocks (0 : Matrix PUnit PUnit ℝ)
      (unitRow v) (unitRow v).transpose (-G)).det := by
  have hUnit : IsUnit G.det := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  have hNegUnit : IsUnit (-G).det := by
    rw [Matrix.det_neg]
    exact ((isUnit_iff_ne_zero.mpr (by norm_num : (-1 : ℝ) ≠ 0)).pow _).mul hUnit
  let := Matrix.invertibleOfIsUnitDet (-G) hNegUnit
  have hinv : (-G)⁻¹ = -G⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [neg_mul_neg, Matrix.nonsing_inv_mul _ hUnit]
  have hproduct : 0 < (Matrix.fromBlocks (0 : Matrix PUnit PUnit ℝ)
      (unitRow v) (unitRow v).transpose (-G)).det * (-1 : ℝ) ^ n := by
    rw [Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv, hinv, Matrix.mul_neg,
      Matrix.neg_mul, zero_sub, neg_neg, Matrix.det_neg, Fintype.card_fin,
      Matrix.det_unique (unitRow v * G⁻¹ * (unitRow v).transpose)]
    have hquad := hG.inv.dotProduct_mulVec_pos hv
    have hq :
        (unitRow v * G⁻¹ * (unitRow v).transpose) default default =
        dotProduct (star v) (G⁻¹.mulVec v) := by
      rw [Matrix.mul_assoc]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, unitRow, dotProduct, Matrix.mulVec,
        Pi.star_apply, star_trivial]
    rw [hq]
    have he : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (-1 : ℝ) ^ n * G.det * dotProduct (star v) (G⁻¹.mulVec v) * (-1 : ℝ) ^ n =
          ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (G.det * dotProduct (star v) (G⁻¹.mulVec v)) := by ring
      _ > 0 := by rw [he, one_mul]; exact mul_pos hG.det_pos hquad
  simpa only [mul_comm] using hproduct

private theorem harmonic_det (α : ℝ) (ha : 0 < α) (n : ℕ) (hn : 1 ≤ n) :
    0 < (-1 : ℝ) ^ n * (Matrix.of fun i j : Fin (n + 1) => harmH α (i.val + j.val)).det := by
  let H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j => harmH α (i.val + j.val)
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := diffMatrix n * H * (diffMatrix n).transpose
  let v : Fin n → ℝ := fun i => (i.val + 1 : ℝ) ^ (-α)
  let e : PUnit.{1} ⊕ Fin n ≃ Fin (n + 1) :=
    (Equiv.sumComm PUnit (Fin n)).trans ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans
      (finSuccEquiv n).symm)
  have e₀ (u : PUnit) : e (.inl u) = 0 := by cases u; simp [e]
  have e₁ (i : Fin n) : e (.inr i) = i.succ := by simp [e]
  have hs : A.submatrix e e =
      Matrix.fromBlocks 0 (unitRow v) (unitRow v).transpose (-gram α n) := by
    apply Matrix.ext
    intro i j
    cases i with
    | inl u =>
      cases j with
      | inl w =>
        simp only [Matrix.submatrix_apply, e₀, A, diff_right_zero, diff_left_zero,
          Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
        simp [H, harmH]
      | inr j =>
        simp only [Matrix.submatrix_apply, e₀, e₁, A, diff_right_succ, diff_left_zero,
          Matrix.fromBlocks_apply₁₂, unitRow]
        simp [H, v, harm_next]
    | inr i =>
      cases j with
      | inl w =>
        simp only [Matrix.submatrix_apply, e₀, e₁, A, diff_right_zero, diff_left_succ,
          Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, unitRow]
        simp [H, v, harm_next]
      | inr j =>
        simp only [Matrix.submatrix_apply, e₁, A, diff_right_succ, diff_left_succ,
          Matrix.fromBlocks_apply₂₂, Matrix.neg_apply]
        have h₁ := harm_next α (i.val + j.val)
        have h₂ := harm_next α (i.val + j.val + 1)
        simp only [H, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc, gram]
        rw [show i.val + 1 + (j.val + 1) = i.val + j.val + 1 + 1 by omega,
          show i.val + (j.val + 1) = i.val + j.val + 1 by omega,
          show i.val + 1 + j.val = i.val + j.val + 1 by omega]
        push_cast at h₁ h₂ ⊢
        have he : ((i.val : ℝ) + j.val + 1 + 1) = (i.val : ℝ) + j.val + 2 := by ring
        rw [he] at h₂
        linarith
  have hdet : (A.submatrix e e).det = H.det := by
    rw [Matrix.det_submatrix_equiv_self]
    dsimp only [A]
    rw [Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, diff_det, one_mul, mul_one]
  have hv : v ≠ 0 := by
    intro h
    have hh := congrFun h ⟨0, by omega⟩
    simp [v] at hh
  change 0 < (-1 : ℝ) ^ n * H.det
  rw [← hdet, hs]
  exact border_sign (gram_posDef ha n) v hv

theorem wishpool_solution : wishpool_target_prop := harmonic_det
