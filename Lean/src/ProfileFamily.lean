import ProfileJets
import ProfileEnergy

/- Appendix B.1 and Lemma 5.9, Euclidean profiles. A single choice
of q and G works for the support, regularity, energy, and line bounds.
No distance variation, change of boundary variables, or scattering
estimate is assumed or asserted here. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Lines

theorem profile_vertical_support {q : Plane → ℝ} (hk : HasCompactSupport q) :
    ∃ R : ℝ, 0 < R ∧ ∀ N : ℝ, 0 < N → ∀ a : ℝ,
      tsupport (profile q N a) ⊆ {z : Plane | |z 1| ≤ R/N} := by
  have h : IsCompact (tsupport q) := hk
  have hp : Continuous (fun z : Plane => z 1) := by fun_prop
  obtain ⟨B,hB⟩ := h.exists_bound_of_continuousOn hp.continuousOn
  refine ⟨1+|B|,by positivity,?_⟩
  intro N hN a
  apply closure_minimal _ (isClosed_le hp.abs continuous_const)
  intro z hz
  have hv : q (verticalMap N z) ≠ 0 := by
    intro e
    exact hz (by rw [profile,e,mul_zero])
  have hv' : verticalMap N z ∈ tsupport q :=
    subset_closure (show verticalMap N z ∈ Function.support q from hv)
  have hb : N * |z 1| ≤ B := by
    simpa [verticalMap,Moments.point_eq,Real.norm_eq_abs,abs_mul,abs_of_pos hN]
      using hB _ hv'
  change |z 1| ≤ (1+|B|)/N
  rw [le_div_iff₀ hN,mul_comm]
  linarith [le_abs_self B]

/-- The scale N can vary continuously. The four constants and the
witness are chosen first. The support bound also provides a uniform
compact box once N ≥ R/c. The line space here has affine coordinates. -/
theorem affine_profile_family {c : ℝ} {r D : ℕ} (hc : 0 < c) (hr : 6 ≤ r)
    (hD : max 20 (r+8) ≤ D) :
    ∃ (q : Plane → ℝ) (G : Plane → ℂ) (C J R E : ℝ),
      AreaWitness c r D q G ∧ 0 < C ∧ 0 < J ∧ 0 < R ∧ 0 < E ∧
      E = (∫ z : Plane, (q z)^2) ∧
      ∀ N : ℝ, 1 ≤ N →
        volume (profileException q N) ≤ ENNReal.ofReal (C / N^2) ∧
        ∀ a : ℝ, ContDiff ℝ r (profile q N a) ∧ HasCompactSupport (profile q N a) ∧
          (a ≠ 0 → profile q N a ≠ 0) ∧
          tsupport (profile q N a) ⊆ {z : Plane | |z 0| ≤ c ∧ |z 1| ≤ R/N} ∧
          (∀ i : ℕ, i ≤ r → ∀ z : Plane, ‖iteratedFDeriv ℝ i (profile q N a) z‖ ≤
            |a| * J * N^i) ∧
          (∫ z : Plane, (profile q N a z)^2) = (a^2/N) * E ∧
          tsupport (lineIntegral (profile q N a)) ⊆ profileException q N ∧
          (∀ s, lineIntegral (profile q N a) s = a * (G (N • s)).im) := by
  obtain ⟨q,G,C,hw,hC,_,hs⟩ := shrinking_lines hc hr hD
  have hq := hw.2.1
  have hk := hw.2.2.1
  obtain ⟨J,hJ,hj⟩ := profile_jet_bounds hq hk
  obtain ⟨R,hR,hv⟩ := profile_vertical_support hk
  have hE := profile_base_energy_pos hw.1 hq.continuous hk
  refine ⟨q,G,C,J,R,_,hw,hC,hJ,hR,hE,rfl,?_⟩
  intro N hN
  have hn := zero_lt_one.trans_le hN
  obtain ⟨he,hf⟩ := hs N hn
  refine ⟨he,?_⟩
  intro a
  obtain ⟨hreg,hcomp,hx,hne,hline,hid⟩ := hf a
  exact ⟨hreg,hcomp,hne,fun z hz => ⟨hx hz,hv N hn a hz⟩,
    hj N hN a,profile_energy hq.continuous hk hn a,hline,hid⟩

/-- A freely chosen power m of amplitude suppression is allowed.
The energy has an extra N⁻¹ from the transverse Jacobian. -/
theorem amplitude_powers {q : Plane → ℝ} {r : ℕ}
    (hq : ContDiff ℝ r q) (hk : HasCompactSupport q) :
    ∃ J : ℝ, 0 < J ∧ ∀ N : ℝ, 1 ≤ N → ∀ b : ℝ, ∀ m : ℕ,
      (∫ z : Plane, (profile q N (b / N^m) z)^2) =
        (b^2 / N^(2*m+1)) * (∫ z : Plane, (q z)^2) ∧
      ∀ i : ℕ, i ≤ r → i ≤ m → ∀ z : Plane,
        ‖iteratedFDeriv ℝ i (profile q N (b / N^m)) z‖ ≤ |b| * J / N^(m-i) := by
  obtain ⟨J,hJ,hj⟩ := profile_jet_bounds hq hk
  refine ⟨J,hJ,?_⟩
  intro N hN b m
  have hn := zero_lt_one.trans_le hN
  constructor
  · rw [profile_energy hq.continuous hk hn]
    have he : N^(2*m+1) = (N^m)^2*N := by rw [pow_succ,Nat.mul_comm 2 m,pow_mul]
    rw [he,div_pow]
    simp only [div_eq_mul_inv,mul_inv]
    <;> ring
  intro i hi him z
  apply (hj N hN _ i hi z).trans
  rw [abs_div,abs_of_pos (pow_pos hn m)]
  have he : N^m = N^(m-i) * N^i := by rw [← pow_add,Nat.sub_add_cancel him]
  rw [he]
  exact le_of_eq (by have hne := hn.ne'; field_simp)

#print axioms profile_vertical_support
#print axioms affine_profile_family
#print axioms amplitude_powers
end Helmholtz.Concentration.Lines
end
