import WFB3PerturbSizes
import Helmholtz.EndpointAmplitude

/-!
Theorem 1.2, lines 2104–2148. The perturbations, physical membership,
and both size lower bounds are constructed before the scattering
hypotheses. The latter refer to specified real profiles and contain
neither a tolerance parameter nor an existence assumption for samples.
-/
noncomputable section
namespace Helmholtz.P1S5Flow.Perturb
open Helmholtz.Data Helmholtz.Simple Set Filter Metric MeasureTheory
open scoped Topology ENNReal ContDiff
set_option maxHeartbeats 1200000

def signed (f : Plane → ℝ) (N a m : ℝ) (z : Plane) :=
  1 + a*N^(-m)*f z

def hasPair (S : Set Medium) (f : Plane → ℝ) (N a m : ℝ)
    (J : Medium → Medium → ℝ) (c : ℝ) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, u.n = signed f N a m ∧ v.n = signed f N (-a) m ∧
    c*N^(-m) ≤ J u v

variable {l : ℕ} {β ε D d : ℝ}

theorem perturbation_pairs (hm : 5 ≤ (l:ℝ)+β) (hb : 0 < β)
    (hv : β ≤ 1) (he : 0 < ε) :
    let m := (l:ℝ)+β
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c : ℝ, 0 < c ∧ ∀ N : ℝ, max 1 (4*Real.pi) ≤ N →
        hasPair (smallClass l β ε) (oscillatory N) N a m energyError c ∧
        hasPair (smallClass l β ε) (localized N) N a m uniformError c := by
  let m := (l:ℝ)+β
  obtain ⟨A,hA,H⟩ := profile_scales (l+1)
  have hl : 2 ≤ l := by exact_mod_cast (by linarith : (2:ℝ) ≤ l)
  refine ⟨allowedAmplitude l ε A,allowedAmplitude_pos l he hA,?_⟩
  intro a ha ha'
  let c := min (2*a*Real.sqrt (volume.real core/2)) (2*a)
  have hcore := core_positive
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  intro N h
  obtain ⟨hN,hpi⟩ := max_le_iff.mp h
  have hn := zero_lt_one.trans_le hN
  have hr : (N⁻¹)^m = N^(-m) := by rw [Real.inv_rpow hn.le,Real.rpow_neg hn.le]
  have hi := inv_pos.mpr hn
  have hi' := inv_le_one_of_one_le₀ hN
  obtain ⟨hs,ht⟩ := H N hN
  constructor
  · obtain ⟨u,hu,v,hv',hu',hv'',_,hg⟩ := hs.signed_pair (oscillatory_support N)
      hi hi' hA ha ha' hb hv hl
    rw [hr] at hu' hv'' hg
    refine ⟨u,hu,v,hv',hu',hv'',?_⟩
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hn.le (-m))).trans ?_
    apply (sq_le_sq₀ (by positivity) (show 0 ≤ energyError u v from norm_nonneg _)).mp
    rw [hg,mul_pow (2*a*Real.sqrt _),mul_pow (2*a) (Real.sqrt _),Real.sq_sqrt (by positivity)]
    calc
      _ = (2*a*N^(-m))^2 * (volume.real core/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (oscillatory_mass hpi) (sq_nonneg _)
  · obtain ⟨u,hu,v,hv',hu',hv'',_,_⟩ := ht.signed_pair (localized_support hN)
      hi hi' hA ha ha' hb hv hl
    rw [hr] at hu' hv''
    refine ⟨u,hu,v,hv',hu',hv'',?_⟩
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hn.le (-m))).trans ?_
    apply le_trans _ (pointwise_uniform u v 0)
    have hv0 : localized N 0 = 1 := by
      rw [localized,smul_zero]
      exact profile.one_of_mem_closedBall (mem_closedBall_self profile.rIn_pos.le)
    rw [hu',hv'']
    dsimp only
    rw [hv0,Real.norm_eq_abs]
    exact (le_of_eq (by ring)).trans (le_abs_self _)

def preTolerance (F : Forward) (S : Set Medium) (f : Plane → ℝ)
    (m j a C K N : ℝ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u.n = signed f N a m → v.n = signed f N (-a) m →
    ∀ k ∈ Helmholtz.Data.band K,
      (K ≤ N^((m+j+1)/2) →
        mismatch F u v k ≤ (C*a)*(K*N^(-(m+j)-1/2)) +
          C*a^2*(K^((5:ℝ)/2)*N^(-2*m-2*j))) ∧
      (N^((m+j+1)/2) < K →
        mismatch F u v k ≤ (C*a)*(K*N^(-(m+j)-1/2)) +
          C*(K*N^(2-2*m)) + C*a*N^(2-m) + C*K⁻¹)

def PerturbData (F : Forward) (l : ℕ) (β ε : ℝ) : Prop :=
  let m := (l:ℝ)+β
  let S := smallClass l β ε
  ∃ C b : ℝ, 0 ≤ C ∧ 0 < b ∧ ∀ a : ℝ, 0 < a → a ≤ b →
    ∃ X : ℝ, ∀ᶠ K : ℝ in atTop, ∀ N : ℝ, X ≤ N → N ≤ K/8 →
      preTolerance F S (oscillatory N) m 0 a C K N ∧
      preTolerance F S (localized N) m 1 a C K N

theorem two_perturbations {F : Forward} (hm : 5 ≤ (l:ℝ)+β) (hb : 0 < β)
    (hv : β ≤ 1) (he : 0 < ε) (hd : 0 < d) (hf : PerturbData F l β ε) :
    TwoPerturbations (smallClass l β ε) F ((l:ℝ)+β) D d := by
  obtain ⟨C,b,hC,hb',H⟩ := hf
  obtain ⟨a₀,ha₀,H₀⟩ := perturbation_pairs hm hb hv he
  apply simultaneous_amplitude hm hd hC (lt_min ha₀ hb')
  intro a ha h
  obtain ⟨ha',ha''⟩ := le_min_iff.mp h
  obtain ⟨c,hc,Hc⟩ := H₀ a ha ha'
  obtain ⟨X,HX⟩ := H a ha ha''
  refine ⟨c,max (max 1 (4*Real.pi)) X,hc,?_⟩
  filter_upwards [HX] with K hK
  intro N hN hN'
  obtain ⟨hn,hx⟩ := max_le_iff.mp hN
  obtain ⟨h₀,h₁⟩ := hK N hx hN'
  obtain ⟨⟨u,hu,v,hv',hu',hv'',hi⟩,⟨x,hx',y,hy,hx'',hy',hj⟩⟩ := Hc N hn
  exact ⟨⟨u,hu,v,hv',hi,h₀ u hu v hv' hu' hv''⟩,
    ⟨x,hx',y,hy,hj,h₁ x hx' y hy hx'' hy'⟩⟩

#print axioms perturbation_pairs
#print axioms two_perturbations
end Helmholtz.P1S5Flow.Perturb
end
