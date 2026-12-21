import DirectionalJets

/- Split the highest derivative before summing the remaining product
terms. A bound that puts 2^j on the top term would grow exponentially
in the mode index after iteration. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Angular
open Lines

variable {f g : Plane → ℂ} {x : Plane} {n : ℕ} {A B : ℝ}

theorem smooth_order (h : ContDiff ℝ ∞ f) (i : ℕ) : ContDiff ℝ i f :=
  h.of_le (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)

theorem along_bound (hf : ContDiff ℝ ∞ f) (n : ℕ) (x v : Plane) :
    ‖iteratedFDeriv ℝ n (along f v) x‖ ≤ ‖iteratedFDeriv ℝ (n+1) f x‖ * ‖v‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro u
  rw [along_iterated (smooth_order hf (n+1))]
  apply ((iteratedFDeriv ℝ (n+1) f x).le_opNorm _).trans
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc,Fin.snoc_last]
  exact le_of_eq (by ring)

theorem lift_along_bound (hf : ContDiff ℝ ∞ f) (hA : 0 ≤ A)
    (h : ∀ v : Plane, ‖iteratedFDeriv ℝ n (along f v) x‖ ≤ A * ‖v‖) :
    ‖iteratedFDeriv ℝ (n+1) f x‖ ≤ A := by
  apply ContinuousMultilinearMap.opNorm_le_bound hA
  intro m
  let v := m (Fin.last n)
  let u : Fin n → Plane := fun i => m i.castSucc
  have he : (Fin.snoc u v : Fin (n+1) → Plane) = m := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [Fin.snoc_last]
    · rw [Fin.snoc_castSucc]
  have hi := (iteratedFDeriv ℝ n (along f v) x).le_opNorm u
  rw [along_iterated (smooth_order hf (n+1)),he] at hi
  apply hi.trans
  apply (mul_le_mul_of_nonneg_right (h v) (by positivity : 0 ≤ ∏ k, ‖u k‖)).trans
  rw [Fin.prod_univ_castSucc (fun j => ‖m j‖)]
  change A*‖v‖*(∏ k, ‖u k‖) ≤ A*((∏ k, ‖u k‖)*‖v‖)
  exact le_of_eq (by ring)

theorem derivative_sum (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ) (x : Plane) :
    ‖iteratedFDeriv ℝ n (fun z => f z + g z) x‖ ≤
      ‖iteratedFDeriv ℝ n f x‖ + ‖iteratedFDeriv ℝ n g x‖ := by
  induction n generalizing f g with
  | zero => simpa only [norm_iteratedFDeriv_zero] using norm_add_le (f x) (g x)
  | succ n ih =>
    apply lift_along_bound (hf.add hg) (by positivity)
    intro v
    have he : along (fun z => f z + g z) v = fun z => along f v z + along g v z := by
      funext z
      have hd := (((contDiff_infty_iff_fderiv.mp hf).1 z).hasFDerivAt.add
        ((contDiff_infty_iff_fderiv.mp hg).1 z).hasFDerivAt).fderiv
      exact DFunLike.congr_fun hd v
    rw [he,add_mul]
    exact (ih (smooth_along hf v) (smooth_along hg v)).trans
      (add_le_add (along_bound hf _ _ _) (along_bound hg _ _ _))

theorem derivative_product (n : ℕ) (x : Plane)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hs : ∀ i : ℕ, i < n → ‖iteratedFDeriv ℝ i f x‖ ≤ A)
    (ht : ∀ i : ℕ, i ≤ n → ‖iteratedFDeriv ℝ i g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun z => f z * g z) x‖ ≤
      ‖iteratedFDeriv ℝ n f x‖*‖g x‖ + ((2:ℝ)^n-1)*A*B := by
  induction n generalizing f g A B with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ n ih =>
    have htwo : 0 ≤ (2:ℝ)^(n+1)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    apply lift_along_bound (hf.mul hg) (add_nonneg (by positivity)
      (mul_nonneg (mul_nonneg htwo ha) hb))
    intro v
    have hfv (i : ℕ) (hi : i < n) :
        ‖iteratedFDeriv ℝ i (along f v) x‖ ≤ A * ‖v‖ :=
      (along_bound hf _ _ _).trans
        (mul_le_mul_of_nonneg_right (hs _ (by omega)) (norm_nonneg _))
    have hgv (i : ℕ) (hi : i ≤ n) :
        ‖iteratedFDeriv ℝ i (along g v) x‖ ≤ B * ‖v‖ :=
      (along_bound hg _ _ _).trans
        (mul_le_mul_of_nonneg_right (ht _ (by omega)) (norm_nonneg _))
    have he : along (fun z => f z * g z) v =
        fun z => f z * along g v z + along f v z * g z := by
      rw [along_mul hf hg]
      funext z
      rw [mul_comm (g z)]
    rw [he]
    apply (derivative_sum (hf.mul (smooth_along hg v)) ((smooth_along hf v).mul hg) n x).trans
    have h₁ := ih hf (smooth_along hg v) ha (by positivity : 0 ≤ B*‖v‖)
      (fun i hi => hs i (by omega)) hgv
    have h₂ := ih (smooth_along hf v) hg (by positivity : 0 ≤ A*‖v‖) hb
      hfv (fun i hi => ht i (by omega))
    have h₃ : ‖along g v x‖ ≤ B*‖v‖ := by
      simpa only [norm_iteratedFDeriv_zero] using hgv 0 (Nat.zero_le n)
    have h₄ := mul_le_mul (hs n (Nat.lt_succ_self n)) h₃ (norm_nonneg _) ha
    have h₅ := mul_le_mul_of_nonneg_right (along_bound hf n x v) (norm_nonneg (g x))
    rw [pow_succ]
    linarith

#print axioms smooth_order
#print axioms along_bound
#print axioms lift_along_bound
#print axioms derivative_sum
#print axioms derivative_product
end Helmholtz.Concentration.Angular
end
