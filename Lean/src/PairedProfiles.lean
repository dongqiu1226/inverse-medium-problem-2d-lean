import MediumEscape

/- Frequency scaling with an arbitrary real smoothness exponent.
The amplitude budget precedes m,N and b; there is no integrality
assumption on m. All estimates refer to the single profile selected
by quadratic_profile_distance. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial
open Lines Lines.Endpoint BTwo

def amplitude (N m b : ℝ) := b / N^m

theorem power_law {N : ℝ} (hN : 0 < N) (m b : ℝ) :
    (2 * amplitude N m b)^2 / N = 4*b^2 / N^(2*m+1) ∧
    (amplitude N m b)^2*N^2 = b^2 / N^(2*m-2) := by
  have hm : N^(2*m) = (N^m)^2 := by
    rw [two_mul,Real.rpow_add hN,pow_two]
  have htwo : N^(2:ℝ) = N^2 := by simpa using Real.rpow_natCast N 2
  unfold amplitude
  rw [Real.rpow_add hN,Real.rpow_one,Real.rpow_sub hN,hm,htwo]
  have hn := hN.ne'
  have hp := (Real.rpow_pos_of_pos hN m).ne'
  constructor <;> field_simp <;> ring

theorem amplitude_bound {N m : ℝ} (hN : 1 ≤ N) (hm : 1 ≤ m) (b : ℝ) :
    |amplitude N m b| * N ≤ |b| := by
  have hp := zero_lt_one.trans_le hN
  have hv : N ≤ N^m := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN hm
  have hx := Real.rpow_pos_of_pos hp m
  rw [amplitude,abs_div,abs_of_pos hx,div_mul_eq_mul_div,div_le_iff₀ hx]
  exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)

theorem power_profile_jets {q : Plane → ℝ} {r : ℕ}
    (hq : ContDiff ℝ r q) (hk : HasCompactSupport q) :
    ∃ J : ℝ, 0 < J ∧ ∀ N : ℝ, 1 ≤ N → ∀ m b : ℝ,
      ∀ i : ℕ, i ≤ r → ∀ z : Plane,
        ‖iteratedFDeriv ℝ i (profile q N (amplitude N m b)) z‖ ≤
          |b| * J * N^((i:ℝ)-m) := by
  obtain ⟨J,hJ,h⟩ := profile_jet_bounds hq hk
  refine ⟨J,hJ,?_⟩
  intro N hN m b i hi z
  apply (h N hN _ i hi z).trans
  have hn := zero_lt_one.trans_le hN
  rw [amplitude,abs_div,abs_of_pos (Real.rpow_pos_of_pos hn m),
    Real.rpow_sub hn,Real.rpow_natCast]
  exact le_of_eq (by ring)

theorem medium_difference (q : Plane → ℝ) (N a : ℝ) (z : Plane) :
    medium (profile q N 1) a z - medium (profile q N 1) (-a) z =
      profile q N (2*a) z := by
  unfold medium profile
  ring

theorem power_energy {q : Plane → ℝ} (hq : Continuous q) (hk : HasCompactSupport q)
    {N : ℝ} (hN : 0 < N) (m b : ℝ) :
    let a := amplitude N m b
    let f := profile q N 1
    (∫ z : Plane, (medium f a z - medium f (-a) z)^2) =
      (4*b^2/N^(2*m+1)) * (∫ z : Plane, (q z)^2) := by
  dsimp only
  simp_rw [medium_difference]
  rw [profile_energy hq hk hN,(power_law hN m b).1]

def escapes (m : Plane → ℝ) : Prop :=
  ∀ X P : ℝ → Plane, solves m X P → ∀ R s t : ℝ, energy m X P s = 1 →
    ‖X s‖ ≤ R → 4*R < |t-s| → R < ‖X t‖

/-- A simultaneous first-order family, with explicit remaining mismatch
to any stronger, higher-order travel estimate in the manuscript. -/
theorem paired_profiles {c : ℝ} {r D : ℕ} (hc : 0 < c) (hc' : c < 1/32)
    (hr : 6 ≤ r) (hD : max 20 (r+8) ≤ D) :
    ∃ (q : Plane → ℝ) (G : Plane → ℂ) (J C A N₀ E : ℝ),
      AreaWitness c r D q G ∧ 0 < J ∧ 0 < C ∧ 0 < A ∧ 1 ≤ N₀ ∧
      0 < E ∧ E = (∫ z : Plane, (q z)^2) ∧
      ∀ N : ℝ, N₀ ≤ N →
        let f := profile q N 1
        let S := boundaryException (1/3) (profileException q N)
        MeasurableSet S ∧ volume S ≤ ENNReal.ofReal (C/N^2) ∧
        ContDiff ℝ r f ∧ tsupport f ⊆ K ∧ f ≠ 0 ∧
        ∀ m : ℝ, 1 ≤ m → ∀ b : ℝ, |b| ≤ A →
          let a := amplitude N m b
          (∀ z, 1/2 ≤ medium f a z ∧ medium f a z ≤ 2 ∧
            1/2 ≤ medium f (-a) z ∧ medium f (-a) z ≤ 2) ∧
          escapes (medium f a) ∧ escapes (medium f (-a)) ∧
          (∫ z : Plane, (medium f a z - medium f (-a) z)^2) = (4*b^2/N^(2*m+1)) * E ∧
          (∀ i : ℕ, i ≤ r → ∀ z : Plane,
            ‖iteratedFDeriv ℝ i (profile q N a) z‖ ≤ |b| * J * N^((i:ℝ)-m)) ∧
          ∀ uv : ℝ × ℝ, canonical (1/3) uv → uv ∉ S →
            let z := circlePoint (1/3) uv.1
            let w := circlePoint (1/3) uv.2
            firstVariation f z w = 0 ∧
            |transit f a z w - transit f (-a) z w| ≤ 2*J^2*b^2/N^(2*m-2) := by
  obtain ⟨q,G,C,L,T,hw,hC,hL,hT,h⟩ := quadratic_profile_distance hc hc' hr hD
  obtain ⟨A,U,hA,hU,hu⟩ := profile_escape hc hc' (by omega : 1 ≤ r) hw
  obtain ⟨J,hJ,hj⟩ := power_profile_jets hw.2.1 hw.2.2.1
  have hE := profile_base_energy_pos hw.1 hw.2.1.continuous hw.2.2.1
  refine ⟨q,G,max L J,C,min A ((1/2)/L),max T U,_,hw,
    hL.trans_le (le_max_left _ _),hC,lt_min hA (by positivity),hT.trans (le_max_left _ _),
    hE,rfl,?_⟩
  intro N hN
  obtain ⟨ht,hu'⟩ := max_le_iff.mp hN
  obtain ⟨hm,hv,hf,hk,hne,htravel⟩ := h N ht
  have hn := hT.trans ht
  have hp := zero_lt_one.trans_le hn
  refine ⟨hm,hv,hf,hk,hne,?_⟩
  intro m h₀ b hb
  let a := amplitude N m b
  have hcap : |a| * N ≤ A := (amplitude_bound hn h₀ b).trans ((le_min_iff.mp hb).1)
  obtain ⟨hplus,he₁⟩ := hu N hu' a hcap
  obtain ⟨hminus,he₂⟩ := hu N hu' (-a) (by rwa [abs_neg])
  have hab : |a| ≤ |b| := (le_mul_of_one_le_right (abs_nonneg a) hn).trans
    (amplitude_bound hn h₀ b)
  have hs : |a| * L ≤ 1/2 := (le_div_iff₀ hL).mp (hab.trans ((le_min_iff.mp hb).2))
  refine ⟨fun z => ⟨(hplus z).1,(hplus z).2,hminus z⟩,he₁,he₂,
    power_energy hw.2.1.continuous hw.2.2.1 hp m b,?_,?_⟩
  · intro i hi z
    exact (hj N hn m b i hi z).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right L J) (abs_nonneg _))
        (Real.rpow_nonneg hp.le _))
  intro uv hcan hout
  obtain ⟨hzero,hbound⟩ := (htravel a hs).2 uv hcan hout
  refine ⟨hzero,hbound.trans ?_⟩
  have hsq := pow_le_pow_left₀ hL.le (le_max_left L J) 2
  calc
    _ = 2*L^2*(a^2*N^2) := by ring
    _ ≤ 2*(max L J)^2*(a^2*N^2) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by positivity)
    _ = _ := by
      change 2*(max L J)^2*(amplitude N m b ^ 2*N^2) = _
      rw [(power_law hp m b).2]
      ring

#print axioms power_law
#print axioms amplitude_bound
#print axioms power_profile_jets
#print axioms medium_difference
#print axioms power_energy
#print axioms paired_profiles
end Helmholtz.Concentration.Virial
end
