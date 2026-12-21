import HourDUniformFlight
import HourFTerminalGap

/-! A common compact set strictly inside the outgoing region. First
wait until all trajectories have left an enlarged disk. On the flat
part of each trajectory the radial momentum has derivative twice
the conserved energy. One further positive time gives a common
strict margin for the sign of the momentum. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Real Topology ContDiff
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (Trajectory)
open Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Rounding.Coarse
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (outgoingSet)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.Terminal (Arrival)
namespace Helmholtz.HourD.Flight

def chamber (R D : ℝ) : Set (Plane × Plane) :=
  closedBall 0 D ∩ {z | R ≤ ‖z.1‖ ∧ 1 ≤ inner ℝ z.1 z.2}

theorem chamber_compact (R D : ℝ) : IsCompact (chamber R D) :=
  (isCompact_closedBall _ _).inter_right
    ((isClosed_le continuous_const continuous_fst.norm).inter
      (isClosed_le (continuous_const (y := (1 : ℝ))) (show Continuous (fun z : Plane × Plane => inner ℝ z.1 z.2) from continuous_fst.inner continuous_snd)))

theorem chamber_subset {r R D : ℝ} (hr : r < R) :
    chamber R D ⊆ outgoingSet r (|D|+1) := by
  rintro z ⟨hz,hx,hp⟩
  have hn := mem_closedBall_zero_iff.mp hz
  rw [Prod.norm_def] at hn
  have hd : D < |D|+1 := by linarith [le_abs_self D]
  exact ⟨hr.trans_le hx,(le_max_left _ _).trans_lt (hn.trans_lt hd),
    zero_lt_one.trans_le hp,(le_max_right _ _).trans_lt (hn.trans_lt hd)⟩

variable {m : Plane → ℝ} {C T₁ R t a b : ℝ} {z : ℝ → Plane × Plane}

def reach (R C b t : ℝ) := |R|+b*C+1+outputCost C b*|t|
def delay (R C b T₁ a : ℝ) := T₁+(1+(reach R C b T₁)^2)/(2*a)

theorem delay_gt (ha : 0 < a) (R C b T₁ : ℝ) : T₁ < delay R C b T₁ a := by
  unfold delay
  exact lt_add_of_pos_right _ (by positivity)

theorem dot_gain (hm : Bounds m C) (hd : ContDiff ℝ 1 m) (hf : flatOutside m R)
    (hz : actual m z) (ha : 0 < a) (he : level m (z 0) ∈ Icc a b)
    (hx : ‖(z 0).1‖ ≤ R) (hout : ∀ s, T₁ ≤ s → R < ‖(z s).1‖)
    (ht : delay R C b T₁ a ≤ t) : 1 ≤ inner ℝ (z t).1 (z t).2 := by
  let g (s : ℝ) := inner ℝ (z s).1 (z s).2 - (2*a)*s
  have hc := hz.cont hm hd
  have h₁ := (delay_gt ha R C b T₁).le.trans ht
  have hg (s : ℝ) (hs : T₁ ≤ s) :
      HasDerivAt g (2*level m (z 0)-2*a) s := by
    obtain ⟨hu,hv⟩ := exterior_derivative hf hz (hout s hs)
    have hq : ‖(z s).2‖^2 = level m (z 0) := by
      have h : level m (z s) = level m (z 0) :=
        energy_conserved (hd.differentiable one_ne_zero) hm.pos hz 0 _
      rwa [level,hf _ (hout s hs),div_one] at h
    have h := (hu.inner ℝ hv).sub ((hasDerivAt_id' s).const_mul (2*a))
    simp only [real_inner_smul_left,real_inner_self_eq_norm_sq,inner_zero_right,
      add_zero,mul_one,hq] at h
    simpa only [zero_add,Pi.sub_def,g] using h
  have hmono : MonotoneOn g (Icc T₁ t) := by
    have hcont : Continuous g := (hc.fst.inner hc.snd).sub (continuous_const.mul continuous_id)
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcont.continuousOn
    · intro s hs
      exact (hg s (interior_subset hs).1).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hg s (interior_subset hs).1).deriv]
      linarith [he.1]
  have hg' := hmono (left_mem_Icc.mpr h₁) (right_mem_Icc.mpr h₁) h₁
  have hs := position_size hm hd hz hx (show |level m (z 0)| ≤ b by
    rw [abs_of_pos (ha.trans_le he.1)]; exact he.2) T₁
  change ‖z T₁‖ ≤ reach R C b T₁ at hs
  rw [Prod.norm_def] at hs
  have hdot : |inner ℝ (z T₁).1 (z T₁).2| ≤ (reach R C b T₁)^2 := by
    rw [← Real.norm_eq_abs,pow_two]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul ((le_max_left _ _).trans hs)
      ((le_max_right _ _).trans hs) (norm_nonneg _) ((norm_nonneg _).trans
        ((le_max_left _ _).trans hs)))
  have htime : 1+(reach R C b T₁)^2 ≤ (t-T₁)*(2*a) :=
    (div_le_iff₀ (by positivity : 0 < 2*a)).mp (le_sub_iff_add_le'.mpr ht)
  unfold g at hg'
  linarith [(abs_le.mp hdot).1]

variable {G : ClassAt} {S : ℝ} {χ : ℝ → ℝ}

theorem arrival (hg : compactEscape G) (hc : 0 < C) (hs : 3/2 < S)
    (ha : 0 < a) (hb : 0 < b) (hχ : tsupport χ ⊆ Icc a b) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∃ (K : Set (Plane × Plane)) (R : ℝ),
      0 < R ∧ IsCompact K ∧ K ⊆ outgoingSet (S+1) R ∧
      ∀ (m : ℝ → Plane → ℝ) (Ψ : ℝ → ℝ → Plane × Plane → Plane × Plane),
      (∀ᶠ h in 𝓝[>] (0:ℝ), m h ∈ G h ∧ Bounds (m h) C ∧ ContDiff ℝ 1 (m h) ∧
        flatOutside (m h) (3/2)) →
      (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ q, Trajectory (m h) q (fun t => Ψ h t q)) →
        Arrival m Ψ χ S T₀ T K := by
  let B := 3*S+1
  let u := a/2
  let v := b+a/2
  have hu : 0 < u := by unfold u; positivity
  have hv : 0 < v := by unfold v; positivity
  obtain ⟨T₁,ht₁,h⟩ := uniform_departure hg hc hu hv B
  let T₀ := delay B C v T₁ u
  have h₀ : T₁ < T₀ := delay_gt hu _ _ _ _
  refine ⟨T₀,ht₁.trans h₀,?_⟩
  intro T hT
  let D := reach B C v T
  refine ⟨chamber B D,|D|+1,by positivity,chamber_compact _ _,
    chamber_subset (by unfold B; linarith),?_⟩
  intro m Ψ hm hΨ
  refine ⟨a/2,hu,?_⟩
  filter_upwards [h,hm,hΨ] with s hd hms hf
  intro t ht q hq he
  let z := fun t => Ψ s t q
  have hz : actual (m s) z := actual_of_trajectory (hf q)
  have hi : z 0 = q := (hf q).1
  obtain ⟨E,hE,hgap⟩ := he
  have he' : level (m s) (z 0) ∈ Icc u v := by
    rw [hi,level]
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hgap
    obtain ⟨h₃,h₄⟩ := hχ hE
    unfold u v
    constructor <;> linarith
  have hx : ‖(z 0).1‖ ≤ B := by rw [hi]; unfold B; linarith
  obtain ⟨hmem,hb',hd',hflat⟩ := hms
  have hflat' : flatOutside (m s) B :=
    fun x hx => hflat _ ((by unfold B; linarith : 3/2 < B).trans hx)
  have hout := hd _ hmem hb' hd' hflat' z hz he' hx
  have h₁ := h₀.le.trans ht.1
  refine ⟨mem_closedBall_zero_iff.mpr ?_,(hout _ h₁).le,
    dot_gain hb' hd' hflat' hz hu he' hx hout ht.1⟩
  have hsize := position_size hb' hd' hz hx (show |level (m s) (z 0)| ≤ v by
    rw [abs_of_pos (hu.trans_le he'.1)]; exact he'.2) t
  have hnn : 0 ≤ outputCost C v := by unfold outputCost; positivity
  exact hsize.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (by rw [abs_of_nonneg (ht₁.le.trans h₁),abs_of_nonneg
      ((ht₁.le.trans h₁).trans ht.2)]; exact ht.2) hnn))

#print axioms chamber_compact
#print axioms chamber_subset
#print axioms dot_gain
#print axioms arrival
end Helmholtz.HourD.Flight
end
