import DiskGraf

/-!
# The same local inverse for plane waves and point sources

Class C, Lemmas 5.1 and 5.8. At frequency k>0 the same two local
multipliers, the same free kernel and the same inverse are used for
all point and plane incidences. A point measurement is defined by
evaluating the scattered potential, with the direct source removed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate
namespace Helmholtz.Optimality.AngularParity.Disk
open Helmholtz.Radial Helmholtz.Simple.CircularData Helmholtz.Concentration

def PointEquation (H : Profile) (k R : ℝ) (N : ℕ) (a : ℝ)
    (v : Bool → ℝ → State) : Prop :=
  ∀ s t, ∀ᵐ z ∂μ, v s t z = pointKernel H k R t z + scattered H k N a v s t z

def pointMeasured (H : Profile) (k R : ℝ) (N : ℕ) (a : ℝ)
    (P : Bool → ℝ → ℝ → ℂ) : Prop :=
  ∃ v, PointEquation H k R N a v ∧
    ∀ s β α, P s β α = scattered H k N a v s α (R • axis β)

section
variable {H : Profile} (d : Relations H) (h : Nicholson H)
  {k R : ℝ} (hk : 0 < k) (hR : 1 ≤ R)
  {N : ℕ} {a : ℝ} {G : Operator State} {M D : Bool → Operator State}
  (hG : ∀ v, ∀ᵐ x ∂μ, G v x = ∫ y, green H k ‖x-y‖ * v y ∂μ)
  (hM : ∀ s v, ∀ᵐ x ∂μ, M s v x = multiplier N a s x * v x)
  (hD : ∀ s v, D s v = v + G (M s (D s v)))

include hG hM in
theorem local_source (v : Bool → ℝ → State) (s : Bool) (t : ℝ) :
    ∀ᵐ z ∂μ, G (M s (v s t)) z = scattered H k N a v s t z := by
  filter_upwards [hG (M s (v s t))] with z hz
  rw [hz,scattered]
  apply integral_congr_ae
  filter_upwards [hM s (v s t)] with y hy
  rw [hy]

include hG hM in
theorem point_equation_iff (v : Bool → ℝ → State) :
    PointEquation H k R N a v ↔
    ∀ s t, v s t = pointState d h hk hR t + G (M s (v s t)) := by
  have he (s : Bool) (t : ℝ) :
      ∀ᵐ z ∂μ, (pointState d h hk hR t + G (M s (v s t))) z =
        pointKernel H k R t z + scattered H k N a v s t z := by
    filter_upwards [Lp.coeFn_add (pointState d h hk hR t) (G (M s (v s t))),
      point_value d h hk hR t,local_source hG hM v s t] with z he hp hg
    rw [he,Pi.add_apply,hp,hg]
  constructor
  · intro hv s t
    apply Lp.ext
    filter_upwards [he s t,hv s t] with z he' hv'
    exact hv'.trans he'.symm
  · intro hv s t
    filter_upwards [he s t] with z hz
    exact (congrArg (fun w : State => w z) (hv s t)).trans hz

include d h hk hR hG hM hD in
theorem point_solution (hu : Unique G M) :
    ∃! v, PointEquation H k R N a v := by
  let v := fun s t => D s (pointState d h hk hR t)
  refine ⟨v,(point_equation_iff d h hk hR hG hM v).mpr (fun s t => hD s _),?_⟩
  intro w hw
  funext s t
  apply sub_eq_zero.mp
  apply hu s
  rw [map_sub,map_sub]
  have he := (point_equation_iff d h hk hR hG hM w).mp hw s t
  exact (congrArg₂ (fun x y : State => x-y) he (hD s (pointState d h hk hR t))).trans
    (by unfold v; abel)

include d h hk hR hG hM hD in
theorem unique_point_data (hu : Unique G M) :
    ∃! P, pointMeasured H k R N a P := by
  obtain ⟨v,hv,huniq⟩ := point_solution d h hk hR hG hM hD hu
  refine ⟨fun s β α => scattered H k N a v s α (R • axis β),⟨v,hv,fun _ _ _ => rfl⟩,?_⟩
  rintro P ⟨w,hw,hP⟩
  have he := huniq w hw
  subst w
  funext s β α
  exact hP s β α

include d h hk hR hM in
theorem point_response (v : Bool → ℝ → State)
    (hv : ∀ s t, D s (pointState d h hk hR t) = v s t) (s : Bool) (β α : ℝ) :
    scattered H k N a v s α (R • axis β) =
      measurement (diskResponse k ((M s).comp (D s))) (pointState d h hk hR)
        (pointState d h hk hR) 1 β α := by
  let p := pointState d h hk hR
  change _ = 1 * ((k:ℂ)^2 * inner ℂ (conjugateState (p β)) (M s (D s (p α))))
  have hv' : D s (p α) = v s α := hv _ _
  rw [one_mul,hv',MeasureTheory.L2.inner_def,← integral_const_mul,scattered]
  apply integral_congr_ae
  filter_upwards [domain_ae,hM s (v s α),conjugate_point (p β),
    point_value d h hk hR β] with z hz hm hc hp
  have hp' : p β z = pointKernel H k R β z := hp
  have hg : 0 < gap R β z := (half_pos (zero_lt_one.trans_le hR)).trans_le
    (gap_bounded hR β hz).2
  change green H k (gap R β z) * _ = _
  rw [hm,hc,hp',pointKernel,green,if_neg hg.ne',abs_of_pos (mul_pos hk hg),RCLike.inner_apply]
  simp
  <;> ring

include d h hk hR hG hM hD in
theorem point_representation (hu : Unique G M) {P : Bool → ℝ → ℝ → ℂ}
    (hP : pointMeasured H k R N a P) (s : Bool) :
    P s = measurement (diskResponse k ((M s).comp (D s))) (pointState d h hk hR)
      (pointState d h hk hR) 1 := by
  obtain ⟨w,hw,he⟩ := hP
  have hv (j : Bool) (t : ℝ) : D j (pointState d h hk hR t) = w j t := by
    apply sub_eq_zero.mp
    apply hu j
    rw [map_sub,map_sub]
    exact (congrArg₂ (fun x y : State => x-y) (hD j (pointState d h hk hR t))
      ((point_equation_iff d h hk hR hG hM w).mp hw j t)).trans (by abel)
  funext β α
  exact (he s β α).trans (point_response d h hk hR hM w hv s β α)

end

theorem arc_sq (P : Bool → ℝ → ℝ → ℂ) :
    arcError P ^ 2 = areaEnergy (fun β α => P false β α - P true β α) := by
  unfold arcError continuousError
  exact Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))

theorem response_difference (Q : Bool → Response State) (g f : ℝ → State) (c : ℂ)
    {W : Bool → ℝ → ℝ → ℂ} (hw : ∀ s, W s = measurement (Q s) g f c) :
    areaEnergy (measurement (Q false - Q true) g f c) = arcError W ^ 2 := by
  rw [arc_sq]
  have he : measurement (Q false - Q true) g f c = fun β α => W false β α - W true β α := by
    funext β α
    rw [hw,hw]
    simp only [measurement,ContinuousLinearMap.sub_apply,mul_sub]
  rw [he]

def nearTail (k R a : ℝ) :=
  32 * ‖periodC‖^2 * k^3 * a^2 * (μ.real univ)^2 *
    (4/5:ℝ)^cutoffIndex (k*R) * (2*(cutoffIndex (k*R) : ℝ)+11)^3 / R^2

theorem tail_amplitude {k R a : ℝ} (hk : 0 < k) (hr : 0 < R)
    (Q : Bool → Response State) (hq : ∀ s, ‖Q s‖ ≤ 2*k^2*a) :
    remainderCost k (k*R) (Q false-Q true) ≤ nearTail k R a := by
  have hq' : ‖Q false-Q true‖ ≤ 4*k^2*a := by
    calc
      _ ≤ ‖Q false‖ + ‖Q true‖ := norm_sub_le (Q false) (Q true)
      _ ≤ 2*k^2*a + 2*k^2*a := add_le_add (hq false) (hq true)
      _ = 4*k^2*a := by ring
  have hu : responseBound (Q false-Q true) ≤ (‖periodC‖ * (4*k^2*a))^2 :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hq' (norm_nonneg _)) _
  rw [remainder_simplify (mul_pos hk hr)]
  calc
    _ ≤ 2*k * (‖periodC‖ * (4*k^2*a))^2 * (μ.real univ)^2 *
        (4/5:ℝ)^cutoffIndex (k*R) * (2*(cutoffIndex (k*R) : ℝ)+11)^3 / (k*R)^2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by unfold nearTail; field_simp <;> ring

/-- In particular no regularity or decay of the point-source solution is
assumed. Its existence and uniqueness use only the disk inverse. -/
theorem joint_data {H : Profile} (d : Relations H) (h : Nicholson H)
    (hLimit : Tendsto (normalizedRadial H) atTop (𝓝 hankelLead))
    {B : ℝ} (hB : 0 ≤ B) {N : ℕ} (hN : 1 ≤ N) (hlarge : (2*freeC*B)^2 ≤ N)
    {m b k : ℝ} (hm : 2 ≤ m) (hb : |b| ≤ B) (hk : 0 < k) (hK : k ≤ 2*N/Real.exp 1)
    {R : ℝ} (hR : 1 ≤ R) :
    (∃! F, measured H k N (b/(N:ℝ)^m) F) ∧ (∃! P, pointMeasured H k R N (b/(N:ℝ)^m) P) := by
  have hex := unique_measurement d h hLimit hB hN hlarge hm hb hk hK
  refine ⟨hex,?_⟩
  obtain ⟨F,hF,_⟩ := hex
  obtain ⟨G,M,D,hG,hM,hD,hu,_⟩ := shared_operators d h hLimit hB hN hlarge hm hb hk hK hF
  exact unique_point_data d h hk hR hG hM hD hu

/-- The angular cutoff depends on kR. It is independent of the angular
index N of the perturbation and is never substituted for that index. -/
theorem joint_data_energy {H : Profile} (d : Relations H) (h : Nicholson H)
    (hLimit : Tendsto (normalizedRadial H) atTop (𝓝 hankelLead))
    {B : ℝ} (hB : 0 ≤ B) {N : ℕ} (hN : 1 ≤ N) (hlarge : (2*freeC*B)^2 ≤ N)
    {m b k : ℝ} (hm : 2 ≤ m) (hb : |b| ≤ B) (hk : 0 < k) (hK : k ≤ 2*N/Real.exp 1)
    {R : ℝ} (hR : 1 ≤ R) (hg : ScalarGraf H k R)
    {F P : Bool → ℝ → ℝ → ℂ} (hF : measured H k N (b/(N:ℝ)^m) F)
    (hP : pointMeasured H k R N (b/(N:ℝ)^m) P) :
    k * arcError P ^ 2 ≤ 8*π * arcError F ^ 2 + nearTail k R (|b|/(N:ℝ)^m) := by
  obtain ⟨G,M,D,hG,hM,hD,hu,hQ⟩ := shared_operators d h hLimit hB hN hlarge hm hb hk hK hF
  let Q := fun s => diskResponse k ((M s).comp (D s))
  let p := pointState d h hk hR
  have hn := response_difference Q p p 1 (point_representation d h hk hR hG hM hD hu hP)
  have hf := response_difference Q (negativeWave k) (positiveWave k) (farPrefactor k)
    (W := F) (fun s => (hQ s).2)
  have he := disk_graf_energy d h hk hR hg (Q false-Q true)
  rw [hn,hf] at he
  exact he.trans (add_le_add le_rfl
    (tail_amplitude hk (zero_lt_one.trans_le hR) Q (fun s => (hQ s).1)))

#print axioms local_source
#print axioms point_equation_iff
#print axioms point_solution
#print axioms unique_point_data
#print axioms point_response
#print axioms point_representation
#print axioms arc_sq
#print axioms response_difference
#print axioms tail_amplitude
#print axioms joint_data
#print axioms joint_data_energy

end Helmholtz.Optimality.AngularParity.Disk
end
