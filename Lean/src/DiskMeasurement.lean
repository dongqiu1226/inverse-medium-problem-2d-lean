import DiskRadiation

/-!
# From the physical far-field limit to the two common normalizations

Class C, Lemma 5.8 and the low-frequency part of the optimality
construction. The frequency range is real, open at zero and closed at
2N/e. The constants for the limiting measurements are independent of
any positive lower endpoint. The original medium and its energy are
those of AngularGradient.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff
namespace Helmholtz.Optimality.AngularParity.Disk
open Helmholtz.Concentration

def normalizedArc := ENNReal.ofReal ((2*Real.pi)⁻¹) • arc

def arcError (F : Bool → ℝ → ℝ → ℂ) :=
  continuousError (fun β α => F false β α - F true β α)

def normalizedError (F : Bool → ℝ → ℝ → ℂ) :=
  Real.sqrt (∫ β, (∫ α, ‖F false β α - F true β α‖^2 ∂normalizedArc) ∂normalizedArc)

def measured (H : Helmholtz.Radial.Profile) (k : ℝ) (N : ℕ) (a : ℝ)
    (F : Bool → ℝ → ℝ → ℂ) : Prop :=
  ∃ u, outgoingEquation k (green H k) N a u ∧ FarField H k N a u F

theorem arc_mass : arc univ = ENNReal.ofReal (2*Real.pi) := by
  rw [arc,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc,sub_zero]

theorem normalized_mass : normalizedArc univ = 1 := by
  rw [normalizedArc,Measure.smul_apply,smul_eq_mul,arc_mass,
    ← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ (by positivity),ENNReal.ofReal_one]

theorem normalization {F : Bool → ℝ → ℝ → ℂ}
    (hi : Integrable (fun z : ℝ × ℝ => ‖F false z.1 z.2 - F true z.1 z.2‖^2) (arc.prod arc)) :
    normalizedError F = arcError F / (2*Real.pi) := by
  let g (z : ℝ × ℝ) := ‖F false z.1 z.2 - F true z.1 z.2‖^2
  have h := integral_prod g hi
  unfold g at h
  have hπ : 0 < 2*Real.pi := by positivity
  unfold normalizedError normalizedArc arcError continuousError
  simp_rw [integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr hπ.le),smul_eq_mul]
  rw [integral_const_mul,← mul_assoc,← pow_two,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (inv_nonneg.mpr hπ.le),div_eq_inv_mul]
  rw [h]

/-- Existence is proved before identifying any supplied observation.
The two signs of a single perturbation share the same background. -/
theorem unique_measurement {H : Helmholtz.Radial.Profile} (d : Helmholtz.Radial.Relations H)
    (h : Helmholtz.Radial.Nicholson H)
    (hLimit : Tendsto (normalizedRadial H) atTop (𝓝 hankelLead))
    {B : ℝ} (hB : 0 ≤ B) {N : ℕ} (hN : 1 ≤ N) (hlarge : (2*freeC*B)^2 ≤ N)
    {m b k : ℝ} (hm : 2 ≤ m) (hb : |b| ≤ B) (hk : 0 < k) (hK : k ≤ 2*N/Real.exp 1) :
    ∃! F, measured H k N (b/(N:ℝ)^m) F := by
  obtain ⟨u,_,hu,huniq,_,_⟩ := low_frequency d h hB hN hlarge hm hb hk hK
  have hlim := physical_limit d h hLimit hB hN hlarge hm hb hk hK hu
  refine ⟨_,⟨u,hu,hlim⟩,?_⟩
  rintro F ⟨v,hv,hF⟩
  rw [huniq v hv] at hF
  exact far_unique hF hlim

/-- Notice the exact k sqrt(k) at the lower end. No bound involving
an inverse power of k is used when passing from the volume source to
the far field. -/
theorem measurement_bound {H : Helmholtz.Radial.Profile} (d : Helmholtz.Radial.Relations H)
    (h : Helmholtz.Radial.Nicholson H)
    (hLimit : Tendsto (normalizedRadial H) atTop (𝓝 hankelLead))
    {B : ℝ} (hB : 0 ≤ B) {N : ℕ} (hN : 1 ≤ N) (hlarge : (2*freeC*B)^2 ≤ N)
    {m b k : ℝ} (hm : 2 ≤ m) (hb : |b| ≤ B) (hk : 0 < k) (hK : k ≤ 2*N/Real.exp 1)
    {F : Bool → ℝ → ℝ → ℂ} (hF : measured H k N (b/(N:ℝ)^m) F) :
    normalizedError F = arcError F/(2*Real.pi) ∧
    arcError F ≤ 64*Real.pi*(k*Real.sqrt k / Real.sqrt (8*Real.pi))*
      (|b|/(N:ℝ)^m)*area μ*(Real.exp 1/4)^(truncation N) := by
  obtain ⟨u,_,hu,huniq,hi,herr⟩ := low_frequency d h hB hN hlarge hm hb hk hK
  obtain ⟨v,hv,hF'⟩ := hF
  rw [huniq v hv] at hF'
  rw [far_unique hF' (physical_limit d h hLimit hB hN hlarge hm hb hk hK hu)]
  exact ⟨normalization hi,herr⟩

theorem rapid_measurement (P : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, 1 ≤ N → (2*freeC*B)^2 ≤ N →
    ∀ m : ℝ, 2 ≤ m → ∀ b : ℝ, |b| ≤ B → ∀ k : ℝ, 0 < k → k ≤ 2*N/Real.exp 1 →
    ∀ H : Helmholtz.Radial.Profile, Helmholtz.Radial.Relations H →
    Helmholtz.Radial.Nicholson H → Tendsto (normalizedRadial H) atTop (𝓝 hankelLead) →
      (∃! F, measured H k N (b/(N:ℝ)^m) F) ∧
      ∀ F, measured H k N (b/(N:ℝ)^m) F →
        normalizedError F = arcError F/(2*Real.pi) ∧ arcError F ≤ D * |b| * (N:ℝ)^(-P) := by
  obtain ⟨D,hD,hrapid⟩ := low_frequency_rapid P hB
  refine ⟨D,hD,?_⟩
  intro N hN hlarge m hm b hb k hk hK H d h hLimit
  refine ⟨unique_measurement d h hLimit hB hN hlarge hm hb hk hK,?_⟩
  intro F hF
  have hnorm := (measurement_bound d h hLimit hB hN hlarge hm hb hk hK hF).1
  obtain ⟨u,hu,hf⟩ := hF
  refine ⟨hnorm,?_⟩
  rw [far_unique hf (physical_limit d h hLimit hB hN hlarge hm hb hk hK hu)]
  exact hrapid N hN hlarge m hm b hb k hk hK H d h u hu

/-- Only this elementary admissibility criterion is taken from
AngularGradient. It says nothing about the nonlinear measurement. -/
def basicGeometry (n : Plane → ℝ) : Prop :=
  ContDiff ℝ ∞ n ∧ (∀ z : Plane, 1/4 ≤ ‖z‖ → n z = 1) ∧
    ∀ z : Plane, 1/2 ≤ n z ∧ n z ≤ 2 ∧ ‖fderiv ℝ n z‖ * ‖z‖ ≤ n z

theorem choose_bound {C : ℝ} (hc : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 1 ≤ N → ∀ m : ℝ, 2 ≤ m →
      ∀ b : ℝ, |b| ≤ B →
        |b/(N:ℝ)^m| * (1+C*(N+1:ℝ)) ≤ 1/2 := by
  let B := (1/2)/(1+2*C)
  have hc' : 0 < 1+2*C := by positivity
  refine ⟨B,by unfold B; positivity,?_⟩
  intro N hN m hm b hb
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have ht := Real.rpow_pos_of_pos (zero_lt_one.trans_le hn) m
  have hp : (N:ℝ) ≤ (N:ℝ)^m := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn (by linarith : (1:ℝ) ≤ m)
  have hscale : 1+C*(N+1:ℝ) ≤ (1+2*C)*(N:ℝ)^m := by
    have h₁ : 1+C*(N+1:ℝ) ≤ (1+2*C)*N := by
      nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hn)]
    exact h₁.trans (mul_le_mul_of_nonneg_left hp hc'.le)
  rw [abs_div,abs_of_pos ht]
  calc
    _ ≤ (B/(N:ℝ)^m)*((1+2*C)*(N:ℝ)^m) := by
      exact mul_le_mul (div_le_div_of_nonneg_right hb ht.le) hscale
        (by positivity) (by unfold B; positivity)
    _ = _ := by unfold B; field_simp

theorem pair_admissible :
    ∃ B E : ℝ, 0 < B ∧ 0 < E ∧ ∀ N : ℕ, 1 ≤ N → ∀ m : ℝ, 2 ≤ m →
    ∀ b : ℝ, |b| ≤ B →
      let a := b/(N:ℝ)^m
      (∀ s : Bool, basicGeometry (signedMedium N a s)) ∧
      (∫ z : Plane, (signedMedium N a false z - signedMedium N a true z)^2) = 4*a^2*E := by
  obtain ⟨E,hE,hgap⟩ := Angular.medium_pair_energy
  obtain ⟨C,hC,hprior⟩ := Angular.medium_bounds
  obtain ⟨B,hB,hb⟩ := choose_bound hC
  refine ⟨B,E,hB,hE,?_⟩
  intro N hN m hm b h
  have h₀ := hb N hN m hm b h
  refine ⟨?_,hgap N hN _⟩
  intro s
  cases s with
  | false => exact hprior N _ h₀
  | true => exact hprior N (-(b/(N:ℝ)^m)) (by rw [abs_neg]; exact h₀)

/-- One fixed positive amplitude. The envelope and the actual two media
are chosen before any decay order, order of regularity or frequency. -/
theorem fixed_pair :
    ∃ B E : ℝ, ∃ N₀ : ℕ, 0 < B ∧ 0 < E ∧ 1 ≤ N₀ ∧
    ∀ P : ℝ, ∃ D : ℝ, 0 < D ∧ ∀ N : ℕ, N₀ ≤ N → ∀ m : ℝ, 2 ≤ m →
      let a := B/(N:ℝ)^m
      (∀ s : Bool, basicGeometry (signedMedium N a s)) ∧
      (∫ z : Plane, (signedMedium N a false z - signedMedium N a true z)^2) = 4*a^2*E ∧
      0 < 4*a^2*E ∧
      ∀ k : ℝ, 0 < k → k ≤ 2*N/Real.exp 1 →
      ∀ H : Helmholtz.Radial.Profile, Helmholtz.Radial.Relations H →
      Helmholtz.Radial.Nicholson H → Tendsto (normalizedRadial H) atTop (𝓝 hankelLead) →
        (∃! F, measured H k N a F) ∧
        ∀ F, measured H k N a F →
          normalizedError F = arcError F/(2*Real.pi) ∧ arcError F ≤ D*B*(N:ℝ)^(-P) := by
  obtain ⟨B,E,hB,hE,hpair⟩ := pair_admissible
  let N₀ := max 1 ⌈(2*freeC*B)^2⌉₊
  refine ⟨B,E,N₀,hB,hE,le_max_left _ _,?_⟩
  intro P
  obtain ⟨D,hD,he⟩ := rapid_measurement P hB.le
  refine ⟨D,hD,?_⟩
  intro N hN m hm
  have hn : 1 ≤ N := (le_max_left _ _).trans hN
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have ht : (2*freeC*B)^2 ≤ (N:ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr ((le_max_right _ _).trans hN))
  have hb : |B| ≤ B := (abs_of_pos hB).le
  obtain ⟨h₁,h₂⟩ := hpair N hn m hm B hb
  refine ⟨h₁,h₂,?_,?_⟩
  · exact mul_pos (mul_pos (by norm_num) (pow_pos
      (div_pos hB (Real.rpow_pos_of_pos hn' m)) 2)) hE
  · intro k hk hK H d h hLimit
    simpa only [abs_of_pos hB] using he N hn ht m hm B hb k hk hK H d h hLimit

#print axioms arc_mass
#print axioms normalized_mass
#print axioms normalization
#print axioms unique_measurement
#print axioms measurement_bound
#print axioms rapid_measurement
#print axioms choose_bound
#print axioms pair_admissible
#print axioms fixed_pair

end Helmholtz.Optimality.AngularParity.Disk
end
