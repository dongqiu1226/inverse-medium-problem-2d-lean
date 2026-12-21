import FiniteAreaProof

/- Appendix B.1 and the shrinking set of affine lines used for Lemma 5.9.
Here x is not dilated. In the space of lines BOTH slope and intercept
are dilated. This computation concerns affine lines, before any change
to geodesic coordinates. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Lines

/-- The weighted estimate used by the earlier moment argument follows
after construction. Compactness itself was obtained by translation
averaging, without this estimate. -/
theorem vertical_weight_of_compact {q : Plane → ℝ} (hc : Continuous q)
    (hk : HasCompactSupport q) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Plane, |q z| * (1+|z 1|)^m ≤ C := by
  have h : Continuous (fun z : Plane => |q z| * (1+|z 1|)^m) := by fun_prop
  have ht : IsCompact (tsupport q) := hk
  obtain ⟨B,hB⟩ := ht.exists_bound_of_continuousOn h.continuousOn
  refine ⟨1+|B|,by positivity,?_⟩
  intro z
  by_cases hz : q z = 0
  · rw [hz,abs_zero,zero_mul]
    positivity
  have hs : z ∈ tsupport q := subset_closure (show z ∈ Function.support q from hz)
  have hu := hB z hs
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |q z| * (1+|z 1|)^m)] at hu
  linarith [le_abs_self B]

def verticalMap (N : ℝ) (z : Plane) : Plane := Moments.point (z 0) (N*z 1)

theorem verticalMap_cont (N : ℝ) : Continuous (verticalMap N) := by
  unfold verticalMap Moments.point
  fun_prop

theorem verticalMap_left {N : ℝ} (hN : 0 < N) (z : Plane) :
    verticalMap N⁻¹ (verticalMap N z) = z := by
  ext i
  fin_cases i <;> simp [verticalMap,Moments.point_eq,inv_mul_cancel_left₀ hN.ne']

theorem verticalMap_right {N : ℝ} (hN : 0 < N) (z : Plane) :
    verticalMap N (verticalMap N⁻¹ z) = z := by
  simpa only [inv_inv] using verticalMap_left (inv_pos.mpr hN) z

def profile (q : Plane → ℝ) (N a : ℝ) (z : Plane) : ℝ :=
  a * q (verticalMap N z)

theorem profile_reg {q : Plane → ℝ} {r : ℕ} (hq : ContDiff ℝ r q) (N a : ℝ) :
    ContDiff ℝ r (profile q N a) := by
  have hm : ContDiff ℝ r (verticalMap N) := by
    unfold verticalMap Moments.point
    fun_prop
  exact contDiff_const.mul (hq.comp hm)

theorem profile_compact {q : Plane → ℝ} (hq : HasCompactSupport q)
    {N : ℝ} (hN : 0 < N) (a : ℝ) : HasCompactSupport (profile q N a) := by
  have hk : IsCompact (tsupport q) := hq
  apply HasCompactSupport.intro (hk.image (verticalMap_cont N⁻¹))
  intro z hz
  have hv : q (verticalMap N z) = 0 := by
    by_contra h
    exact hz ⟨verticalMap N z,subset_closure (show verticalMap N z ∈ Function.support q
      from h),verticalMap_left hN z⟩
  rw [profile,hv,mul_zero]

theorem profile_nonzero {q : Plane → ℝ} (hq : q ≠ 0)
    {N a : ℝ} (hN : 0 < N) (ha : a ≠ 0) : profile q N a ≠ 0 := by
  intro he
  apply hq
  funext z
  have hx := congrFun he (verticalMap N⁻¹ z)
  change a * q (verticalMap N (verticalMap N⁻¹ z)) = 0 at hx
  rw [verticalMap_right hN] at hx
  exact (mul_eq_zero.mp hx).resolve_left ha

theorem profile_strip {q : Plane → ℝ} {c : ℝ}
    (hs : tsupport q ⊆ {z : Plane | |z 0| ≤ c}) (N a : ℝ) :
    tsupport (profile q N a) ⊆ {z : Plane | |z 0| ≤ c} := by
  apply closure_minimal _ (isClosed_le (by fun_prop) continuous_const)
  intro z hz
  have ht : q (verticalMap N z) ≠ 0 := by
    intro h
    exact hz (by rw [profile,h,mul_zero])
  have hu := hs (subset_closure (show verticalMap N z ∈ Function.support q from ht))
  simpa [verticalMap,Moments.point_eq] using hu

/-- The integration variable is x, hence there is no factor 1/N. -/
theorem profile_line (q : Plane → ℝ) (N a : ℝ) (s : Plane) :
    lineIntegral (profile q N a) s = a * lineIntegral q (N • s) := by
  have he (x : ℝ) :
      verticalMap N !₂[x,s 1 + s 0 * x] =
        (!₂[x,(N • s) 1 + (N • s) 0 * x] : Plane) := by
    ext i
    fin_cases i <;> simp [verticalMap,Moments.point_eq] <;> ring
  unfold lineIntegral profile
  simp_rw [he]
  rw [integral_const_mul]

def profileException (q : Plane → ℝ) (N : ℝ) : Set Plane :=
  (fun s : Plane => N • s) ⁻¹' tsupport (lineIntegral q)

theorem profileException_closed (q : Plane → ℝ) (N : ℝ) :
    IsClosed (profileException q N) :=
  (isClosed_tsupport (lineIntegral q)).preimage
    (show Continuous (fun s : Plane => N • s) by fun_prop)

theorem off_profileException {q : Plane → ℝ} {N : ℝ} {s : Plane}
    (hs : s ∉ profileException q N) (a : ℝ) :
    lineIntegral (profile q N a) s = 0 := by
  have hz : lineIntegral q (N • s) = 0 := by
    by_contra h
    exact hs (subset_closure (show N • s ∈ Function.support (lineIntegral q) from h))
  rw [profile_line,hz,mul_zero]

theorem profile_line_support (q : Plane → ℝ) (N a : ℝ) :
    tsupport (lineIntegral (profile q N a)) ⊆ profileException q N := by
  apply closure_minimal _ (profileException_closed q N)
  intro s hs
  by_contra h
  exact hs (off_profileException h a)

theorem profile_support_eq (q : Plane → ℝ) {N a : ℝ} (hN : 0 < N) (ha : a ≠ 0) :
    tsupport (lineIntegral (profile q N a)) = profileException q N := by
  apply Subset.antisymm (profile_line_support q N a)
  have hb : tsupport (lineIntegral q) ⊆
      (fun t : Plane => N⁻¹ • t) ⁻¹' tsupport (lineIntegral (profile q N a)) := by
    apply closure_minimal _
      ((isClosed_tsupport (lineIntegral (profile q N a))).preimage
        (show Continuous (fun t : Plane => N⁻¹ • t) by fun_prop))
    intro t ht
    have hv : lineIntegral (profile q N a) (N⁻¹ • t) ≠ 0 := by
      rw [profile_line,smul_inv_smul₀ hN.ne']
      exact mul_ne_zero ha ht
    exact subset_closure
      (show N⁻¹ • t ∈ Function.support (lineIntegral (profile q N a)) from hv)
  intro s hs
  have hu : N⁻¹ • N • s ∈ tsupport (lineIntegral (profile q N a)) :=
    hb (show N • s ∈ tsupport (lineIntegral q) from hs)
  rwa [inv_smul_smul₀ hN.ne'] at hu

open scoped Pointwise in
theorem profileException_area (q : Plane → ℝ) {N : ℝ} (hN : 0 < N) :
    volume (profileException q N) =
      ENNReal.ofReal ((N^2)⁻¹) * volume (tsupport (lineIntegral q)) := by
  have he : profileException q N = N⁻¹ • tsupport (lineIntegral q) := by
    ext s
    constructor
    · intro hs
      exact ⟨N • s,hs,inv_smul_smul₀ hN.ne' s⟩
    · rintro ⟨t,ht,rfl⟩
      change N • N⁻¹ • t ∈ tsupport (lineIntegral q)
      rwa [smul_inv_smul₀ hN.ne']
  rw [he,Measure.addHaar_smul,finrank_euclideanSpace_fin,inv_pow,
    abs_of_pos (by positivity : 0 < (N^2)⁻¹)]

/-- The line-space constant is selected before the continuous scale N
and before the amplitude. The support conclusion is also valid at a=0. -/
theorem shrinking_lines {c : ℝ} {r D : ℕ} (hc : 0 < c)
    (hr : 6 ≤ r) (hD : max 20 (r+8) ≤ D) :
    ∃ (q : Plane → ℝ) (G : Plane → ℂ) (C : ℝ),
      AreaWitness c r D q G ∧ 0 < C ∧
      (∃ K : ℝ, 0 < K ∧ ∀ x y : ℝ, |q !₂[x,y]| * (1+|y|)^2 ≤ K) ∧
      ∀ N : ℝ, 0 < N →
        volume (profileException q N) ≤ ENNReal.ofReal (C / N^2) ∧
        ∀ a : ℝ, ContDiff ℝ r (profile q N a) ∧ HasCompactSupport (profile q N a) ∧
          tsupport (profile q N a) ⊆ {z : Plane | |z 0| ≤ c} ∧
          (a ≠ 0 → profile q N a ≠ 0) ∧
          tsupport (lineIntegral (profile q N a)) ⊆ profileException q N ∧
          (∀ s : Plane, lineIntegral (profile q N a) s = a * (G (N • s)).im) := by
  let q := reconstructed (imagPart (Poles.candidate c (2*D)))
  let G := Poles.candidate c (2*D)
  have hw : AreaWitness c r D q G := constructed_area hc hr hD
  obtain ⟨hnz,hq,hk,hs,hv,hl,_⟩ := hw
  let V := volume (tsupport (lineIntegral q))
  have hfin : V ≠ ⊤ := ne_of_lt hv
  have hV : 0 ≤ V.toReal := ENNReal.toReal_nonneg
  refine ⟨q,G,1+V.toReal,constructed_area hc hr hD,by positivity,?_,?_⟩
  · obtain ⟨K,hK,h⟩ := vertical_weight_of_compact hq.continuous hk 2
    exact ⟨K,hK,fun x y => by simpa using h !₂[x,y]⟩
  intro N hN
  constructor
  · rw [profileException_area q hN]
    have he : ENNReal.ofReal ((N^2)⁻¹) * V =
        ENNReal.ofReal ((N^2)⁻¹ * V.toReal) := by
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal hfin]
    change ENNReal.ofReal ((N^2)⁻¹) * V ≤ _
    rw [he]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  intro a
  refine ⟨profile_reg hq N a,profile_compact hk hN a,profile_strip hs N a,
    profile_nonzero hnz hN,profile_line_support q N a,?_⟩
  intro s
  rw [profile_line,hl]

#print axioms vertical_weight_of_compact
#print axioms verticalMap_cont
#print axioms verticalMap_left
#print axioms verticalMap_right
#print axioms profile_reg
#print axioms profile_compact
#print axioms profile_nonzero
#print axioms profile_strip
#print axioms profile_line
#print axioms profileException_closed
#print axioms off_profileException
#print axioms profile_line_support
#print axioms profile_support_eq
#print axioms profileException_area
#print axioms shrinking_lines
end Helmholtz.Concentration.Lines
end
