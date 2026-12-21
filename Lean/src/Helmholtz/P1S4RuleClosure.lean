import Helmholtz.P1S4Exterior
import Helmholtz.P1S4Endpoint

/-! Lemma 4.2, C. Allow a second spectral enlargement so that
the bounded generator agrees with the Hamiltonian on an open
neighborhood of the entire first spectral band. -/
noncomputable section
open Set Filter Topology
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Profile
namespace Helmholtz.P1S4Exterior

variable {χ : ℝ → ℝ}

def Guarded (p : Program χ) : Prop :=
  ∃ U : Set ℝ, IsOpen U ∧ tsupport p.η ⊆ U ∧ U ⊆ Ioi 0 ∧
    ∀ r : ℝ, r⁻¹-1 ∈ U → p.q r = ((r⁻¹-1:ℝ):ℂ)

theorem guarded (H : Profile χ) : ∃ p : Program χ, Guarded p := by
  obtain ⟨η,G,he⟩ := H.enlarge
  obtain ⟨β,F,hf⟩ := G.enlarge
  obtain ⟨q,_,hq⟩ := F.clock
  obtain ⟨_,g,hg⟩ := H.clock
  have hβ : tsupport η ⊆ Function.support β :=
    fun u hu => by change β u ≠ 0; rw [hf _ hu]; norm_num
  have hu : ∀ r : ℝ, r⁻¹-1 ∈ tsupport η → q r = ((r⁻¹-1:ℝ):ℂ) :=
    fun r hr => hq.active r (subset_tsupport β (hβ hr))
  have hd : ∀ r : ℝ, r⁻¹-1 ∈ tsupport χ → q r = ((r⁻¹-1:ℝ):ℂ) :=
    fun r hr => hu r (subset_tsupport η (show η (r⁻¹-1) ≠ 0 by rw [he _ hr]; norm_num))
  let p : Program χ := ⟨η,q,g,⟨H,hq.real,hd,hg.scaled⟩,G,he,hu⟩
  exact ⟨p,Function.support β,isOpen_ne_fun F.smooth.continuous continuous_const,hβ,
    fun _ h => F.positive (subset_tsupport β h),fun r hr => hq.active r (subset_tsupport β hr)⟩

theorem Guarded.agrees {p : Program χ} (H : Guarded p) :
    ∃ U : Set ℝ, IsOpen U ∧ tsupport p.η ⊆ U ∧ U ⊆ Ioi 0 ∧
      ∀ (m : Plane → ℝ) (z : Pair), 0 < m z.1 → ‖z.2‖^2 / m z.1 ∈ U →
        clockField p m z = Hamilton m z := by
  obtain ⟨U,hU,hη,hp,hq⟩ := H
  refine ⟨U,hU,hη,hp,?_⟩
  intro m z hm ha
  let r := reciprocal m z
  have hr : 0 < r := by unfold r reciprocal; positivity
  have ht : Tendsto (fun y : ℝ => y⁻¹-1) (𝓝 r) (𝓝 (‖z.2‖^2/m z.1)) := by
    have hu : r⁻¹-1 = ‖z.2‖^2/m z.1 := by unfold r reciprocal; rw [inv_div]; field_simp; ring
    rw [←hu]
    exact ((hasDerivAt_inv hr.ne').sub_const 1).continuousAt
  have he : profile p =ᶠ[𝓝 r] fun y => y⁻¹-1 := by
    filter_upwards [ht.eventually (hU.mem_nhds ha)] with y hy
    rw [profile,hq _ hy,Complex.ofReal_re]
  change (-deriv (profile p) r) • (r^2 • Hamilton m z) = _
  rw [he.deriv_eq,((hasDerivAt_inv hr.ne').sub_const 1).deriv,neg_neg,
    inv_smul_smul₀ (pow_ne_zero 2 hr.ne')]

#print axioms guarded
#print axioms Guarded.agrees
end Helmholtz.P1S4Exterior
end

/-! Lemma 4.2, C. A finite smooth phase cutoff on the active
energy region of a merely C¹ limit. The construction never
differentiates the limiting coefficient in the cutoff. -/
noncomputable section
open Set Filter Topology Metric
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Test Helmholtz.P1S4Principal
open scoped ContDiff
namespace Helmholtz.P1S4Exterior

theorem plateau {F U : Set Pair} (hF : IsCompact F) (hU : IsOpen U) (hs : F ⊆ U) :
    ∃ θ : Pair → ℝ, ContDiff ℝ ∞ θ ∧ tsupport θ ⊆ U ∧
      ∀ z ∈ F, ∀ᶠ y in 𝓝 z, θ y = 1 := by
  obtain ⟨r,hr,hu⟩ := hF.exists_cthickening_subset_open hU hs
  have hp := half_pos hr
  obtain ⟨j,x,b,hx,hb,hs',he⟩ := finite_partition
    (hF.cthickening (r:=r/2)) hp
  let θ : Pair → ℝ := fun z => ∑ i, b i z
  have hd (s : Finset (Fin j)) : ContDiff ℝ ∞ (fun z => ∑ i ∈ s, b i z) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact contDiff_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hb i).add ih
  refine ⟨θ,hd Finset.univ,?_,?_⟩
  · refine Subset.trans ?_ hu
    apply closure_minimal _ isClosed_cthickening
    intro z hz
    by_contra hn
    apply hz
    apply Finset.sum_eq_zero
    intro i _
    by_contra he'
    have h₁ := mem_cthickening_of_dist_le z (x i) (r/2) _ (hx i)
      (by rw [dist_eq_norm]; exact (hs' i z he').le)
    have h₂ := cthickening_cthickening_subset hp.le hp.le F h₁
    rw [add_halves] at h₂
    exact hn h₂
  intro z hz
  filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening hp F hz)] with y hy
  exact he y (thickening_subset_cthickening _ _ hy)

def level (a : Plane → ℝ) (z : Pair) := ‖z.2‖^2/a z.1

variable {χ : ℝ → ℝ}

theorem window_limited {R b T : ℝ} (hR : 0 < R) (hb : 0 ≤ b) (hT : 0 ≤ T) :
    ∃ M : ℝ, Limited M (window R b T) := by
  have h₁ := gap_pos (by positivity : 0 < 3*R+b*T) 0
  obtain ⟨M,_,h₂⟩ := ball_limited 0 0 0 (base (3*R+b*T) 0 0) 0 0 h₁
  refine ⟨M,?_⟩
  rw [window,disk,sub_zero]
  exact h₂.self_of_nhds

theorem focus {a : Plane → ℝ} (ha : Continuous a) (hp : ∀ x, 0 < a x)
    {p : Program χ} {U : Set ℝ} (hU : IsOpen U) (he : tsupport p.η ⊆ U)
    {R b T : ℝ} (hR : 0 < R) (hb : 0 ≤ b) (hT : 0 ≤ T) :
    ∃ α : Pair → ℝ, ContDiff ℝ ∞ α ∧ HasCompactSupport α ∧
      (∀ z ∈ tsupport α, level a z ∈ U) ∧
      (∀ z ∈ tsupport (window R b T - α), level a z ∉ tsupport p.η) := by
  have hv : Continuous (level a) := (continuous_snd.norm.pow 2).div
    (ha.comp continuous_fst) (fun z => (hp _).ne')
  obtain ⟨_,hw⟩ := window_limited hR hb hT
  have hk : HasCompactSupport (window R b T) := hw.pure.compact
  let F := tsupport (window R b T) ∩ level a ⁻¹' tsupport p.η
  have hF : IsCompact F := hk.isCompact.inter_right (isClosed_closure.preimage hv)
  obtain ⟨θ,hθ,hθ',ht⟩ := plateau hF (hU.preimage hv) (fun _ h => he h.2)
  refine ⟨window R b T * θ,hw.smooth.mul hθ,hk.mul_right,fun _ h => hθ'
    (tsupport_mul_subset_right h),?_⟩
  intro z hz hu
  refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
  by_cases hh : z ∈ tsupport (window R b T)
  · filter_upwards [ht z ⟨hh,hu⟩] with y hy
    simp [hy]
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hh] with y hy
  simp [hy]

#print axioms plateau
#print axioms window_limited
#print axioms focus
end Helmholtz.P1S4Exterior
end

/-! Lemma 4.2, C. The radial lower endpoint follows from
compactness on the active band. A pure spatial output is exactly
zero on a separated box, without a calculus assumption. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Test
open Helmholtz.P1S4Propagate
open scoped ContDiff
namespace Helmholtz.P1S4Exterior

def spatial (u : Kernel) (B : ℝ → Op) (h : ℝ) : Prop :=
  (∀ z, u h z = u h (z.1,0)) ∧
  ∀ f : State, ∀ᵐ x : Plane ∂volume, B h f x = u h (x,0) * f x

theorem physical_zero {u : Kernel} {B : ℝ → Op} {h d ε : ℝ} {z : Pair}
    {a : Pair → ℝ} (hu : spatial u B h) (hh : 0 < h) (hd : d^2 < ε)
    (ha : ContDiff ℝ ∞ a) (hk : ∀ y, a y ≠ 0 → ‖y-z‖ ≤ d^2)
    (hn : ¬goal u ε h z) : B h * action h a = 0 := by
  have hl : Limited (d^2+‖z‖) a := by
    refine ⟨ha,?_⟩
    intro y hy
    by_contra he
    exact hy.not_ge ((norm_le_norm_sub_add y z).trans (add_le_add (hk y he) le_rfl))
  ext f : 1
  apply Lp.ext
  filter_upwards [hu.2 (action h a f),hl.eval hh f,Lp.coeFn_zero ℂ 2 (volume : Measure Plane)]
    with x hx hf he
  change B h (action h a f) x = (0:State) x
  rw [hx,he,Pi.zero_apply]
  by_cases hz : u h (x,0) = 0
  · rw [hz,zero_mul]
  have hv (y : Plane) : a (x,y) = 0 := by
    by_contra ha'
    apply hn
    refine ⟨(x,y),subset_tsupport _ ?_,?_⟩
    · exact (hu.1 (x,y)).trans_ne hz
    rw [dist_comm,dist_eq_norm]
    exact (hk _ ha').trans_lt hd
  rw [hf.2]
  simp only [integrand,hv,Complex.ofReal_zero,mul_zero,zero_mul,integral_zero]

theorem momentum_floor {K : Set Pair} (hK : IsCompact K) {a : Plane → ℝ}
    (ha : ∀ z ∈ K, 0 < level a z) :
    ∃ r > 0, ∀ z ∈ K, r ≤ ‖z.2‖ := by
  rcases K.eq_empty_or_nonempty with h|hn
  · exact ⟨1,zero_lt_one,by simp [h]⟩
  obtain ⟨z,hz,hm⟩ := hK.exists_isMinOn hn continuous_snd.norm.continuousOn
  have hp : 0 < ‖z.2‖ := by
    apply norm_pos_iff.mpr
    intro he
    have hu := ha z hz
    simp [level,he] at hu
  exact ⟨_,hp,fun _ h => hm h⟩

#print axioms physical_zero
#print axioms momentum_floor
end Helmholtz.P1S4Exterior
end

/-! Lemma 4.2, C. A list of static semiclassical estimates.
There is no unspecified trajectory, partition, energy derivative
or auxiliary operator in this list. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Principal Helmholtz.P1S4TubeOps Helmholtz.P1S4Propagate
open Helmholtz.P1S4Global Helmholtz.P1S4Selection Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Calculus Helmholtz.P1S4Mean Helmholtz.P1S4Test
open Helmholtz.P1S4Profile
open scoped InnerProduct ContDiff
namespace Helmholtz.P1S4Exterior

structure Remainders {j : ℕ} (initial terminal : Pair → Prop)
    (α : Pair → ℝ) (z : Fin j → Pair) (f : Fin j → Pair → ℝ)
    (Y W Z : Pair → Pair) (B V Q L : Op) (t T d h E M v R b : ℝ) : Prop where
  input : ∀ i, ¬ initial (z i) → ‖action h (f i) * V‖ ≤ E*h^M
  output : ∀ i, ¬ terminal (z i) → ‖B * action h (f i)‖ ≤ E*h^M
  separated : ‖action h (window R b T - α) * L‖ ≤ E*h^M
  spatial : Estimates V Q Z R b T t h E M
  inner : ∀ i k, Products (action h (f k)) (action h (f i)) Q (z k) (z i) W
    (tube (z k) Y t d v (order M)) t d h E M

def Rules (m : ℝ → Plane → ℝ) (u w : Kernel) (B D : ℝ → Op)
    (χ : ℝ → ℝ) (T ε : ℝ) : Prop :=
  ∀ (p : Program χ) (U : Set ℝ), IsOpen U → tsupport p.η ⊆ U → U ⊆ Ioi 0 →
    (∀ (a : Plane → ℝ) (z : Pair), 0 < a z.1 → level a z ∈ U →
      clockField p a z = Hamilton a z) →
    ∀ b > 0, (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, 2*‖clockField p (m h) z‖ ≤ b) →
    ∃ R > 0, ∀ σ a, Limit m σ a →
      ∀ α : Pair → ℝ, ContDiff ℝ ∞ α → HasCompactSupport α →
      (∀ z ∈ tsupport α, level a z ∈ U) →
      (∀ z ∈ tsupport (window R b T - α), level a z ∉ tsupport p.η) →
      ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ (j : ℕ) (z : Fin j → Pair) (f : Fin j → Pair → ℝ),
        (∀ i, z i ∈ tsupport α) → (∀ i, ContDiff ℝ ∞ (f i)) →
        (∀ i y, f i y ≠ 0 → ‖y-z i‖ ≤ d^2) →
        ∀ v ∈ Icc (0:ℝ) 1, ∀ N : ℕ, ∀ᶠ E : ℝ in atTop,
          ∀ᶠ l in atTop, ∀ t, |t| ≤ T →
            let h := σ l
            let J := P1S4Resolvent.resolvent (m h) h
            Remainders (P1S4Propagate.start m w χ 0 ε h)
              (fun x => goal u ε h x ∨ spatial u B h) α z f
              (Hamilton a) (Hamilton (m h)) (clockField p (m h)) (B h)
              (propagator J χ h 0 * (D h)†) (p.Q J) (p.L J h) t T d h E N v R b

theorem compact_action_sub {a b : Pair → ℝ} (ha : ContDiff ℝ ∞ a) (hka : HasCompactSupport a)
    (hb : ContDiff ℝ ∞ b) (hkb : HasCompactSupport b) {h : ℝ} (hh : 0 < h) :
    action h (a-b) = action h a - action h b := by
  obtain ⟨R,hR⟩ := (hka.isCompact.union hkb.isCompact).exists_bound_of_continuousOn
    continuous_id.continuousOn
  exact action_sub hh (R:=R)
    ⟨ha,fun z hz => image_eq_zero_of_notMem_tsupport fun he => hz.not_ge (hR z (Or.inl he))⟩
    ⟨hb,fun z hz => image_eq_zero_of_notMem_tsupport fun he => hz.not_ge (hR z (Or.inr he))⟩

#print axioms compact_action_sub
end Helmholtz.P1S4Exterior
end

/-! Lemma 4.2, C. Reduction of the static cover to the separated
symbol, commutator and Gårding estimates. All moving and fixed
exterior cutoffs are constructed explicitly. -/
noncomputable section
open Set Filter Topology ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.P1S4Moving
open Helmholtz.P1S4Principal Helmholtz.P1S4TubeOps Helmholtz.P1S4Propagate
open Helmholtz.P1S4Global Helmholtz.P1S4Selection Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Calculus Helmholtz.P1S4Mean Helmholtz.P1S4Test
open Helmholtz.P1S4Profile
open scoped InnerProduct
namespace Helmholtz.P1S4Exterior

variable {m : ℝ → Plane → ℝ} {u w : Kernel} {B D : ℝ → Op}
    {χ : ℝ → ℝ} {T ε : ℝ}

theorem source_bound (hd : Cutoff w D) (H : Profile χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ J,
      ‖propagator J χ h 0 * (D h)†‖ ≤ C := by
  obtain ⟨A,hA,ha⟩ := cutoff_uniform hd
  obtain ⟨C,hC,hc⟩ := norm_bound H.smooth.continuous H.compact
  refine ⟨C*A,by positivity,?_⟩
  filter_upwards [ha] with h hh J
  refine (norm_mul_le _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_mul (hc _ _ _) hh (norm_nonneg _) hC.le

set_option maxHeartbeats 800000 in
theorem Rules.analytic (S : Rules m u w B D χ T ε) (hm : Smoothing m)
    (hu : Cutoff u B) (hw : Cutoff w D) (H : Profile χ) (hT : 0 ≤ T) (hε : 0 < ε) :
    P1S4Test.Analytic m u w B D χ T ε := by
  obtain ⟨p,hp⟩ := guarded H
  obtain ⟨U,hU,hη,hu₀,hv⟩ := hp.agrees
  obtain ⟨b,hb,hb'⟩ := clock_speed hm p
  obtain ⟨R,hR,h₁⟩ := S p U hU hη hu₀ hv b hb hb'
  obtain ⟨_,hwin⟩ := window_limited hR hb.le hT
  obtain ⟨A,_,hA⟩ := cutoff_uniform hu
  obtain ⟨F,_,hF⟩ := source_bound hw H
  obtain ⟨G,_,hG⟩ := exterior_bound hR hb.le hT
  refine ⟨p,?_⟩
  intro σ a hl
  obtain ⟨α,hα,hk,ha,hsep⟩ := focus hl.2.1.continuous hl.2.2.1 hU hη hR hb.le hT
  obtain ⟨r,hr,hmin⟩ := momentum_floor (a:=a) hk.isCompact (fun z hz => hu₀ (ha z hz))
  have h₂ := h₁ σ a hl α hα hk ha hsep
  have hδ : ∀ᶠ d in 𝓝[>] (0:ℝ), d^2 < ε := by
    apply eventually_nhdsWithin_of_eventually_nhds
    exact (continuousAt_id.pow 2).eventually (Iio_mem_nhds (show (0:ℝ)^2 < ε by simpa))
  refine ⟨tsupport α,α,r,hk.isCompact,hα,fun z hz => subset_tsupport _ hz,hr,?_⟩
  filter_upwards [h₂,hδ] with d hd hd' j z f hz hf hs v hν N
  obtain ⟨C,_,hC⟩ := observable_bound hR b T (order N) 0
  filter_upwards [hd j z f hz hf hs v hν N,eventually_ge_atTop A,eventually_ge_atTop F,
    eventually_ge_atTop G,eventually_ge_atTop C,eventually_ge_atTop (0:ℝ)]
    with E he ha' hf' hg hc he'
  filter_upwards [he,hl.1.eventually hA,hl.1.eventually hF,hl.1.eventually hb',
    hl.1.eventually self_mem_nhdsWithin] with l h₃ h₄ h₅ h₆ hh t ht
  have hh' : 0 < σ l := hh
  let h := σ l
  have W := h₃ t ht
  refine ⟨⟨exterior h R b T,h₄.trans ha',(h₅ _).trans hf',(hG _ hh').trans hg,
    ?_,?_,?_,?_,W.inner⟩⟩
  · exact fun i hi => W.input i fun he => hi ⟨hmin _ (hz i),he.2⟩
  · intro i hi
    by_cases hs' : spatial u B (σ l)
    · rw [physical_zero hs' hh' hd' (hf i) (hs i) hi,norm_zero]
      exact mul_nonneg he' (Real.rpow_nonneg hh'.le _)
    exact W.output i (not_or.mpr ⟨hi,hs'⟩)
  · rw [exterior,sub_sub_cancel,← compact_action_sub hwin.smooth hwin.pure.compact hα hk hh']
    exact W.separated
  intro τ hτ
  exact W.spatial.walls hR hb.le hh' he' h₆ (fun s h₇ => (hC s h₇ _ hh').trans hc) hτ

def SymbolRules : Prop :=
  ∀ (m : ℝ → Plane → ℝ) (u w : Kernel) (B D : ℝ → Op) (χ : ℝ → ℝ) (T ε : ℝ),
    Smoothing m → Cutoff u B → Cutoff w D → Profile χ → 0 ≤ T → 0 < ε →
    Rules m u w B D χ T ε

theorem SymbolRules.calculus (h : SymbolRules) : Calculus := by
  apply LocalCalculus.calculus
  intro m u w B D χ T ε hm hu hw H hT he
  exact (h _ _ _ _ _ _ _ _ hm hu hw H hT he).analytic hm hu hw H hT he

#print axioms source_bound
#print axioms Rules.analytic
#print axioms SymbolRules.calculus
end Helmholtz.P1S4Exterior
end
