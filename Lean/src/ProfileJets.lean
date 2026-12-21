import ConcentratedProfiles

/- Appendix B.1 to Lemma 5.9. Bound all allowed derivatives of the
same compactly supported profile. The estimate uses no derivative of
the original profile above its stipulated finite order r. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Lines

def verticalLinear (N : ℝ) : Plane →L[ℝ] Plane :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight (!₂[1,0] : Plane) +
    (N • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight (!₂[0,1] : Plane)

theorem verticalLinear_apply (N : ℝ) (z : Plane) :
    verticalLinear N z = verticalMap N z := rfl

theorem plane_norm_square (z : Plane) :
    ‖z‖^2 = (z 0)^2 + (z 1)^2 := by
  rw [EuclideanSpace.norm_eq,Fin.sum_univ_two,Real.sq_sqrt (by positivity)]
  simp only [Real.norm_eq_abs,sq_abs]

theorem verticalLinear_bound {N : ℝ} (hN : 1 ≤ N) (z : Plane) :
    ‖verticalLinear N z‖ ≤ N * ‖z‖ := by
  have hn : 0 ≤ N := zero_le_one.trans hN
  apply le_of_sq_le_sq _ (by positivity)
  rw [plane_norm_square,mul_pow,plane_norm_square]
  have h₀ : verticalLinear N z 0 = z 0 := by
    simp [verticalLinear_apply,verticalMap,Moments.point_eq]
  have h₁ : verticalLinear N z 1 = N*z 1 := by
    simp [verticalLinear_apply,verticalMap,Moments.point_eq]
  rw [h₀,h₁,mul_pow,mul_add]
  exact add_le_add (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hN)) le_rfl

/-- Evaluation of a real multilinear derivative on a fixed tuple. -/
def realTuple {i : ℕ} (m : Fin i → Plane) :
    (Plane [×i]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A => A m
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    (∏ k, ‖m k‖) (by
      intro A
      change ‖A m‖ ≤ _ * ‖A‖
      rw [mul_comm]
      exact A.le_opNorm m)

theorem real_tuple_diff {q : Plane → ℝ} {i : ℕ} (hq : ContDiff ℝ (i+1 : ℕ) q)
    (m : Fin i → Plane) (x : Plane) :
    DifferentiableAt ℝ (fun z => iteratedFDeriv ℝ i q z m) x ∧
    ∀ v : Plane, fderiv ℝ (fun z => iteratedFDeriv ℝ i q z m) x v =
      iteratedFDeriv ℝ (i+1) q x (Fin.cons v m) := by
  have hd : Differentiable ℝ (iteratedFDeriv ℝ i q) :=
    hq.differentiable_iteratedFDeriv (m := i) (by exact_mod_cast Nat.lt_succ_self i)
  have he := (realTuple m).hasFDerivAt.comp x (hd x).hasFDerivAt
  refine ⟨he.differentiableAt,?_⟩
  intro v
  rw [iteratedFDeriv_succ_apply_left,Fin.cons_zero,Fin.tail_cons]
  exact DFunLike.congr_fun he.fderiv v

theorem profile_derivatives {q : Plane → ℝ} {i : ℕ} (hq : ContDiff ℝ i q)
    (N a : ℝ) (z : Plane) (m : Fin i → Plane) :
    iteratedFDeriv ℝ i (profile q N a) z m =
      a * iteratedFDeriv ℝ i q (verticalLinear N z) (fun k => verticalLinear N (m k)) := by
  induction i generalizing z with
  | zero => simp only [iteratedFDeriv_zero_apply,profile,verticalLinear_apply]
  | succ i ih =>
    let L := verticalLinear N
    let u : Fin i → Plane := Fin.tail m
    let w : Fin i → Plane := fun k => L (u k)
    let g (x : Plane) := iteratedFDeriv ℝ i q x w
    let h (x : Plane) := iteratedFDeriv ℝ i (profile q N a) x u
    have hu : (Fin.cons (m 0) u : Fin (i+1) → Plane) = m := by
      funext j
      exact Fin.cases rfl (fun k => by rw [Fin.cons_succ]; rfl) j
    have hw : (Fin.cons (L (m 0)) w : Fin (i+1) → Plane) = (fun k => L (m k)) := by
      funext j
      exact Fin.cases rfl (fun k => by rw [Fin.cons_succ]; rfl) j
    have eq : h = fun x => a * g (L x) :=
      funext fun x => ih (hq.of_le (by exact_mod_cast Nat.le_succ i)) x u
    have ht : fderiv ℝ h z (m 0) = iteratedFDeriv ℝ (i+1) (profile q N a) z m := by
      have h₀ := (real_tuple_diff (profile_reg hq N a) u z).2 (m 0)
      rw [hu] at h₀
      exact h₀
    obtain ⟨hgd,hge⟩ := real_tuple_diff hq w (L z)
    have hd : HasFDerivAt g (fderiv ℝ g (L z)) (L z) := hgd.hasFDerivAt
    have hd' := ((hd.comp z L.hasFDerivAt).const_mul a).fderiv
    rw [← ht,eq]
    calc
      _ = a * fderiv ℝ g (L z) (L (m 0)) := DFunLike.congr_fun hd' (m 0)
      _ = _ := by unfold g; rw [hge,hw]

theorem zero_derivative_off_support {q : Plane → ℝ} {z : Plane}
    (hz : z ∉ tsupport q) (i : ℕ) : iteratedFDeriv ℝ i q z = 0 := by
  induction i generalizing z with
  | zero =>
    have hq : q z = 0 := by
      by_contra h
      exact hz (subset_closure (show z ∈ Function.support q from h))
    ext m
    simp [iteratedFDeriv_zero_apply,hq]
  | succ i ih =>
    have he : iteratedFDeriv ℝ i q =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport q).isOpen_compl.mem_nhds hz] with y hy
      exact ih hy
    ext m
    rw [iteratedFDeriv_succ_apply_left,he.fderiv_eq]
    simp

theorem compact_jets {q : Plane → ℝ} {r : ℕ}
    (hq : ContDiff ℝ r q) (hk : HasCompactSupport q) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : ℕ, i ≤ r → ∀ z : Plane, ‖iteratedFDeriv ℝ i q z‖ ≤ C := by
  have ht : IsCompact (tsupport q) := hk
  have each (i : ℕ) (hi : i ≤ r) :
      ∃ C : ℝ, 0 < C ∧ ∀ z : Plane, ‖iteratedFDeriv ℝ i q z‖ ≤ C := by
    have hd : Continuous (iteratedFDeriv ℝ i q) :=
      hq.continuous_iteratedFDeriv (m := i) (by exact_mod_cast hi)
    obtain ⟨B,hB⟩ := ht.exists_bound_of_continuousOn hd.continuousOn
    refine ⟨1+|B|,by positivity,?_⟩
    intro z
    by_cases hz : z ∈ tsupport q
    · exact (hB z hz).trans (by linarith [le_abs_self B])
    rw [zero_derivative_off_support hz,norm_zero]
    positivity
  suffices aux : ∀ j : ℕ, j ≤ r → ∃ C : ℝ, 0 < C ∧
      ∀ i : ℕ, i ≤ j → ∀ z : Plane, ‖iteratedFDeriv ℝ i q z‖ ≤ C from aux r le_rfl
  intro j
  induction j with
  | zero =>
    intro h
    obtain ⟨C,hC,hc⟩ := each 0 h
    refine ⟨C,hC,?_⟩
    intro i hi
    have he : i = 0 := by omega
    exact he.symm ▸ hc
  | succ j ih =>
    intro h
    obtain ⟨A,hA,ha⟩ := ih (by omega)
    obtain ⟨B,hB,hb⟩ := each (j+1) h
    refine ⟨max A B,hA.trans_le (le_max_left _ _),?_⟩
    intro i hi z
    by_cases hx : i ≤ j
    · exact (ha i hx z).trans (le_max_left _ _)
    have he : i = j+1 := by omega
    rw [he]
    exact (hb z).trans (le_max_right _ _)

/-- One constant works for all real N ≥ 1, signed amplitudes, points and
derivative orders. The exponent is the actual order i. -/
theorem profile_jet_bounds {q : Plane → ℝ} {r : ℕ}
    (hq : ContDiff ℝ r q) (hk : HasCompactSupport q) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ a : ℝ, ∀ i : ℕ, i ≤ r → ∀ z : Plane,
      ‖iteratedFDeriv ℝ i (profile q N a) z‖ ≤ |a| * C * N^i := by
  obtain ⟨C,hC,hc⟩ := compact_jets hq hk
  refine ⟨C,hC,?_⟩
  intro N hN a i hi z
  have hn : 0 ≤ N := zero_le_one.trans hN
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  have hs : ContDiff ℝ i q := hq.of_le (by exact_mod_cast hi)
  rw [profile_derivatives hs,norm_mul,Real.norm_eq_abs]
  let w : Fin i → Plane := fun k => verticalLinear N (m k)
  have hw : (∏ k, ‖w k‖) ≤ N^i * ∏ k, ‖m k‖ := by
    calc
      _ ≤ ∏ k, (N * ‖m k‖) := Finset.prod_le_prod
        (fun k _ => norm_nonneg (w k)) (fun k _ => verticalLinear_bound hN (m k))
      _ = _ := by simp [Finset.prod_mul_distrib]
  have hb := (iteratedFDeriv ℝ i q (verticalLinear N z)).le_opNorm w
  apply (mul_le_mul_of_nonneg_left hb (abs_nonneg a)).trans
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul (hc i hi _) hw (by positivity) hC.le) (abs_nonneg a)).trans
  exact le_of_eq (by ring)

/-- Specialization to the profile reconstructed in Appendix B.1. -/
theorem constructed_profile_jets {c : ℝ} {r D : ℕ} (hc : 0 < c) (hr : 6 ≤ r)
    (hD : max 20 (r+8) ≤ D) :
    let q := reconstructed (imagPart (Poles.candidate c (2*D)))
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ a : ℝ, ∀ i : ℕ, i ≤ r → ∀ z : Plane,
      ‖iteratedFDeriv ℝ i (profile q N a) z‖ ≤ |a| * C * N^i := by
  have hw := constructed_area hc hr hD
  exact profile_jet_bounds hw.2.1 hw.2.2.1

#print axioms verticalLinear_apply
#print axioms plane_norm_square
#print axioms verticalLinear_bound
#print axioms real_tuple_diff
#print axioms profile_derivatives
#print axioms zero_derivative_off_support
#print axioms compact_jets
#print axioms profile_jet_bounds
#print axioms constructed_profile_jets
end Helmholtz.Concentration.Lines
end
