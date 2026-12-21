import FinishADiskPrices

/-! Complete local kernel formula. The off-band bound uses the
unlocalized time estimate and the two evaluation rows. The interior
bound uses the residual with both endpoints spatially localized. -/
noncomputable section
namespace Helmholtz.Main.Evaluation
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ContDiff InnerProduct Real
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (State Pair Represents Smoothing TimeInput timeIntegral)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.P1S4Local (truncate)
open Helmholtz.HourD (Operators)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.WaveWindow.Control (Eligible)
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 3000000

variable {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators}
    {m : ℝ → Plane → ℝ} {χ η «ω» : ℝ → ℝ} {a b R S d k₀ A h E T T₀ : ℝ}

theorem band_outside (e : Interior) (hr : 0 < R) (hm : Smoothing m)
    (u : Energy χ a b) (c : Clock «ω» T) (g : Profile η) (n : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ E ∉ Icc (a^2) (b^2), ∀ p,
      ‖timeIntegral «ω» (evolution R m η χ) h E p‖ ≤ C*h^n/(1+|E|)^n := by
  obtain ⟨K,hK,h₁⟩ := signal_tail hm u.profile c.smooth c.compact isOpen_Ioo u.cover (n+2)
  obtain ⟨L,hL,h₂⟩ := source_budget e hr hm g 0
  refine ⟨1+K*L*L,by positivity,?_⟩
  filter_upwards [h₁,h₂,self_mem_nhdsWithin] with h ht hv hh E hE p
  have hp : 0 < h := hh
  have he : E ∉ Ioo (a^2) (b^2) := fun hz => hE (Ioo_subset_Icc_self hz)
  let F := source m η R h
  have hb (x : Plane) : ‖evaluation F x‖ ≤ L*h⁻¹ := by
    simpa only [norm_iteratedFDeriv_zero, Nat.zero_add,pow_one] using hv.2.2 0 le_rfl x
  have hi : timeIntegral «ω» (evolution R m η χ) h E p =
      fullTime m χ «ω» h E (evaluation F p.1) (evaluation F p.2) :=
    evolution_sample hp F m χ «ω» E p
  rw [hi]
  refine (ht E he _ _).trans ?_
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast]
  calc
    _ ≤ K*h^(n+2)*((1+|E|)^(n+2))⁻¹*(L*h⁻¹)*(L*h⁻¹) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hb _) (by positivity))
        (hb _) (norm_nonneg _) (by positivity)
    _ = K*L*L*h^n/(1+|E|)^(n+2) := by rw [pow_add h]; field_simp <;> ring
    _ ≤ _ := (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg E)) (Nat.le_add_right n 2))).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (by positivity)) (by positivity))

theorem time_local (e : Interior) (q : Homogeneous) (P : Physics Y G D S k₀ A d)
    (hr : 0 < R) (hs : 2*R < S) (hm : Smoothing m)
    (hg : ∀ᶠ h in 𝓝[>] (0:ℝ), Eligible d (m h) ∧ m h ∈ G)
    (u : Energy χ a b) (c : Clock «ω» T) (X : Exit m χ «ω» S T)
    (g : Profile η) (he : ∀ t ∈ tsupport χ, η t = 1)
    (ht : 0 < T₀) (hu : T ≤ 2*T₀) (hw : ∀ t, |t| ≤ T₀ → «ω» t = 1)
    {K : Set Nontrapping.WindowCommutators.Stone.Sc.Pair} (hK : IsCompact K) :
    TimeInput χ (localDensity D R m) (evolution R m η χ) (Icc (a^2) (b^2)) K T₀ := by
  obtain ⟨hj,hrep⟩ := difference_jets e q P hr hs hm (hg.mono fun _ h => h.2) u c g
  have hop := residual_small P hr hs hm hg u c X g he
  have hp := P1S4Mean.rapid hop hrep (WFA0.lipschitz hj)
  have hb (E : ℝ) (hE : E ∈ Icc (a^2) (b^2)) : |E| ≤ b^2 := by
    rw [abs_of_nonneg ((sq_nonneg _).trans hE.1)]
    exact hE.2
  have hc : tsupport χ ⊆ interior (Icc (a^2) (b^2)) :=
    u.cover.trans (interior_maximal Ioo_subset_Icc_self isOpen_Ioo)
  refine ⟨u.profile.smooth,u.profile.compact,hc,isCompact_Icc,
    fun E hE => (sq_pos_of_pos u.pos).trans_le hE.1,hK,ht,«ω»,c.smooth,c.compact,c.even,
    hw,fun t h => c.stop t (hu.trans h),?_,?_,?_,?_⟩
  · filter_upwards [P1S4Resolvent.resolves hm,self_mem_nhdsWithin] with h hJ hh p _
    have hp' : 0 < h := hh
    have hs' : Continuous (P1S4Resolvent.operator m χ h) := time_cont u.profile hp' _ hJ.2
    have he' : Continuous (fun t => evolution R m η χ h t p) :=
      continuous_const.inner (hs'.clm_apply continuous_const)
    exact ((Complex.continuous_ofReal.comp c.smooth.continuous).mul he').integrable_of_hasCompactSupport
      ((c.compact.comp_left Complex.ofReal_zero).mul_right)
  · filter_upwards [hj.1,P1S4Resolvent.resolves hm,self_mem_nhdsWithin] with h hv hJ hh E hE p _
    have v := hv E (hb E hE)
    rw [clip_eq hE,difference_eq hh u.profile c.smooth.continuous c.compact hJ.2] at v
    exact v.contDiffAt
  · intro j n
    obtain ⟨C,hC,hq⟩ := hj.rapid hp j n
    refine ⟨C,hC,?_⟩
    filter_upwards [hq,P1S4Resolvent.resolves hm,self_mem_nhdsWithin] with h hv hJ hh E hE p _
    have v := hv E (hb E hE) trivial p
    rw [clip_eq hE,difference_eq hh u.profile c.smooth.continuous c.compact hJ.2] at v
    exact v
  intro n
  obtain ⟨C,hC,hq⟩ := band_outside e hr hm u c g n
  exact ⟨C,hC,hq.mono fun _ v E hE p _ => v E hE p⟩

def Actual (D : Operators) (R a b : ℝ) (m : ℝ → Plane → ℝ) (η χ : ℝ → ℝ) :=
  ∀ᶠ h in 𝓝[>] (0:ℝ),
    (∀ t : ℝ, Represents
      (truncate 0 R ∘L P1S4Resolvent.operator m χ h t ∘L (truncate 0 R)†)
      (evolution R m η χ h t)) ∧
    (∀ E ∈ Icc (a^2) (b^2), ∃ w : Weights (m h),
      let V := survey R w (D.V (m h) (Real.sqrt E/h))
      Represents (V ∘L densityMap h ∘L V†) (localDensity D R m h E))

theorem actual (e : Interior) (q : Homogeneous) (P : Physics Y G D S k₀ A d)
    (hr : 0 < R) (hs : 2*R < S) (hm : Smoothing m)
    (hg : ∀ᶠ h in 𝓝[>] (0:ℝ), m h ∈ G)
    (u : Energy χ a b) (g : Profile η) (he : ∀ t ∈ tsupport χ, η t = 1) :
    Actual D R a b m η χ := by
  obtain ⟨_,_,h₁⟩ := source_budget e hr hm g 0
  obtain ⟨_,_,h₂⟩ := channel_budget q P hr hs hm hg u.pos u.order 0
  obtain ⟨_,_,_,_,h₃⟩ := weight_uniform hm
  filter_upwards [h₁,h₂,h₃] with h hv hw hw'
  constructor
  · intro t
    rw [← evolution_eq m u.profile g he R h t]
    exact hv.action _
  intro E hE
  have hx := (hw E hE).action (densityMap h)
  rw [channel,dif_pos hw'.2.1] at hx
  refine ⟨Classical.choice hw'.2.1,?_⟩
  rw [localDensity,channel,dif_pos hw'.2.1]
  exact hx

#print axioms time_local
#print axioms actual
end Helmholtz.Main.Evaluation
end
