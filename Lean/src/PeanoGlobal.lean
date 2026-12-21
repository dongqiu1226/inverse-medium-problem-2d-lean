import CnIntegralLimit

/-! A delayed integral construction for a bounded continuous vector
field on phase space. The two signs of time use the same sequence.
This is the existence step for the frozen Hamilton equation. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse.Peano

def delay (δ s : ℝ) := s - max (-δ) (min δ s)

theorem delay_cont (δ : ℝ) : Continuous (delay δ) := by
  unfold delay
  fun_prop

theorem delay_shrinks {r δ s : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hs : |s| ≤ r+δ) : |delay δ s| ≤ r := by
  rw [abs_le] at hs ⊢
  unfold delay
  rcases le_total δ s with h|h
  · rw [min_eq_left h,max_eq_right (by linarith)]
    constructor <;> linarith
  rw [min_eq_right h]
  rcases le_total (-δ) s with a|a
  · rw [max_eq_right a,sub_self]
    exact ⟨neg_nonpos.mpr hr,hr⟩
  rw [max_eq_left a]
  constructor <;> linarith

theorem delay_limit (s : ℝ) :
    Tendsto (fun n : ℕ => delay (n:ℝ)⁻¹ s) atTop (𝓝 s) := by
  have hδ : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have h : Continuous (fun δ : ℝ => delay δ s) := by
    unfold delay
    fun_prop
  have he : delay 0 s = s := by
    rw [delay,neg_zero,max_eq_left (min_le_left _ _),sub_zero]
  simpa only [Function.comp_def,he] using (h.tendsto 0).comp hδ

variable (F : State → State) (z : State)

def iterate (δ : ℝ) : ℕ → ℝ → State
  | 0 => fun _ => z
  | n+1 => corrected z (fun s => F (iterate δ n (delay δ s)))

theorem iterate_zero (δ : ℝ) (n : ℕ) : iterate F z δ n 0 = z := by
  cases n <;> simp [iterate,corrected,prim]

theorem iterate_cont (hF : Continuous F) (δ : ℝ) (n : ℕ) : Continuous (iterate F z δ n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact continuous_const.add (prim_cont (hF.comp (ih.comp (delay_cont δ))))

theorem stabilize {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) (t : ℝ) (ht : |t| ≤ n*δ) :
    iterate F z δ (n+1) t = iterate F z δ n t := by
  induction n generalizing t with
  | zero =>
    have h : t = 0 := abs_nonpos_iff.mp (by simpa using ht)
    rw [h,iterate_zero,iterate_zero]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at ht
    rw [iterate,iterate,corrected,corrected]
    apply congrArg (z + ·)
    refine intervalIntegral.integral_congr ?_
    intro s hs
    have hst : |s| ≤ |t| := by
      rcases le_total 0 t with h|h
      · rw [uIcc_of_le h] at hs
        rw [abs_of_nonneg h,abs_of_nonneg hs.1]
        exact hs.2
      rw [uIcc_of_ge h] at hs
      rw [abs_of_nonpos h,abs_of_nonpos hs.2]
      exact neg_le_neg hs.1
    exact congrArg F (ih _ (delay_shrinks (by positivity) hδ (hst.trans ht)))

def curve (n : ℕ) := iterate F z (n:ℝ)⁻¹ (n*n)
def velocityAt (n : ℕ) (t : ℝ) := F (curve F z n (delay (n:ℝ)⁻¹ t))

theorem approximation (hF : Continuous F) (hb : ∀ x, ‖F x‖ ≤ 1) :
    Defect (curve F z) (velocityAt F z) (1+‖z‖) := by
  refine ⟨by positivity,fun i => ?_,fun i => ?_,fun i t => ?_,?_⟩
  · rw [curve,iterate_zero]
    exact le_add_of_nonneg_left zero_le_one
  · exact hF.comp ((iterate_cont F z hF _ _).comp (delay_cont _))
  · exact (hb _).trans (le_add_of_nonneg_right (norm_nonneg _))
  intro R hR ε hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop R)]
    with n hn t ht
  have h₁ : 0 < (n:ℝ) := hR.trans_lt hn
  have h₂ : |t| ≤ ((n*n:ℕ):ℝ)*(n:ℝ)⁻¹ := by
    rw [Nat.cast_mul,mul_assoc,mul_inv_cancel₀ h₁.ne',mul_one]
    exact ht.trans (le_of_lt hn)
  rw [show curve F z n 0 = z from iterate_zero F z _ _]
  have he := stabilize F z (inv_nonneg.mpr h₁.le) (n*n) t h₂
  change ‖iterate F z (n:ℝ)⁻¹ (n*n) t - iterate F z (n:ℝ)⁻¹ (n*n+1) t‖ ≤ ε
  rw [he,sub_self,norm_zero]
  exact hε.le

theorem bounded (hF : Continuous F) (hb : ∀ x, ‖F x‖ ≤ 1) :
    ∃ X : ℝ → State, X 0 = z ∧ Continuous X ∧
      (∀ t, HasDerivAt X (F (X t)) t) ∧ Speed X 1 := by
  have h := approximation F z hF hb
  obtain ⟨σ,X,hσ,hX,hc⟩ := h.compact
  have hx : X 0 = z := by
    have he : Tendsto (fun i => curve F z (σ i) 0) atTop (𝓝 z) := by
      simp only [curve,iterate_zero]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hc.evaluate 0) he
  have hf (s : ℝ) : Tendsto (fun i => velocityAt F z (σ i) s) atTop (𝓝 (F (X s))) :=
    (hF.tendsto _).comp (hc.together hX ((delay_limit s).comp hσ.tendsto_atTop))
  have hp : X = corrected z (F ∘ X) := by
    funext t
    exact ((h.restrict hσ).limit (f:=F ∘ X) hc hf t).trans (by rw [hx]; rfl)
  refine ⟨X,hx,hX,?_,?_⟩
  · intro t
    have hu : HasDerivAt (corrected z (F ∘ X)) (F (X t)) t :=
      (prim_deriv (hF.comp hX) t).const_add z
    rwa [← hp] at hu
  rw [hp]
  exact corrected_speed (hF.comp hX) (fun _ => hb _) z

#print axioms bounded
end Helmholtz.Concentration.Shortening.Rounding.Coarse.Peano
end



/-! Remove the global speed bound by inverting the elapsed time map.
On successive intervals [s,2s+1] and their negatives the clock gains
a uniform positive amount. This uses only linear growth. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Helmholtz.Concentration.Shortening.Rounding.Coarse.Peano

theorem clock_gain {g : ℝ → ℝ} (hg : Continuous g) {D s a b : ℝ}
    (hd : 0 < D) (hs : 0 ≤ s) (hlen : b-a = s+1)
    (hl : ∀ t ∈ Icc a b, (D*(s+1))⁻¹ ≤ g t) :
    D⁻¹ ≤ prim g b - prim g a := by
  have hp : 0 < s+1 := by positivity
  have hab : a ≤ b := by linarith
  rw [← Trace.integral_prim hg]
  apply le_trans _ (intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (hg.intervalIntegrable _ _) hl)
  rw [intervalIntegral.integral_const,smul_eq_mul,hlen]
  exact le_of_eq (by field_simp)

theorem clock_surj {g : ℝ → ℝ} (hg : Continuous g) {D : ℝ} (hd : 0 < D)
    (hl : ∀ s : ℝ, 0 ≤ s → ∀ t : ℝ, |t| ≤ 2*s+1 → (D*(s+1))⁻¹ ≤ g t) :
    Function.Surjective (prim g) := by
  have step (n : ℕ) : ∃ s : ℝ, 0 ≤ s ∧
      n * D⁻¹ ≤ prim g s ∧ prim g (-s) ≤ -(n * D⁻¹) := by
    induction n with
    | zero => exact ⟨0,le_rfl,by simp [prim]⟩
    | succ n ih =>
      obtain ⟨s,hs,hp,hm⟩ := ih
      have hp' := clock_gain (a:=s) (b:=2*s+1) hg hd hs (by ring)
        (fun t ht => hl s hs t (abs_le.mpr ⟨by linarith [ht.1],ht.2⟩))
      have hm' := clock_gain (a:=-(2*s+1)) (b:=-s) hg hd hs (by ring)
        (fun t ht => hl s hs t (abs_le.mpr ⟨ht.1,by linarith [ht.2]⟩))
      refine ⟨2*s+1,by positivity,?_,?_⟩ <;> rw [Nat.cast_succ] <;> linarith
  intro t
  obtain ⟨n,hn⟩ := exists_nat_gt (|t| * D)
  obtain ⟨s,hs,hp,hm⟩ := step n
  have h : |t| ≤ n * D⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ hd).mpr hn.le
  obtain ⟨r,_,hr⟩ := intermediate_value_Icc (neg_le_self hs) (prim_cont hg).continuousOn
    (show t ∈ Icc (prim g (-s)) (prim g s) from
      ⟨hm.trans (abs_le.mp h).1,(abs_le.mp h).2.trans hp⟩)
  exact ⟨r,hr⟩

theorem invert_clock {g : ℝ → ℝ} (hg : Continuous g) (hp : ∀ s, 0 < g s)
    (hs : Function.Surjective (prim g)) :
    ∃ θ : ℝ → ℝ, θ 0 = 0 ∧ ∀ t, HasDerivAt θ (g (θ t))⁻¹ t := by
  have hm : StrictMono (prim g) :=
    strictMono_of_deriv_pos fun s => by rw [(prim_deriv hg s).deriv]; exact hp s
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (prim g) hm hs
  refine ⟨e.symm,?_,?_⟩
  · have h : e 0 = 0 := by change prim g 0 = 0; simp [prim]
    exact (congrArg e.symm h.symm).trans (e.symm_apply_apply 0)
  intro t
  exact HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt
    (prim_deriv hg (e.symm t)) (hp _).ne' (Eventually.of_forall fun x => e.apply_symm_apply x)

theorem linearPeano : LinearPeano := by
  rintro F hF ⟨B,hB,hg⟩ z
  let G := fun x => (1+‖F x‖)⁻¹ • F x
  have hGc : Continuous G :=
    ((continuous_const.add hF.norm).inv₀
      (fun x => (show 0 < 1+‖F x‖ by positivity).ne')).smul hF
  have hGb (x) : ‖G x‖ ≤ 1 := by
    unfold G
    rw [norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity),mul_one]
    exact le_add_of_nonneg_left zero_le_one
  obtain ⟨X,hx,hc,hv,hs⟩ := bounded G z hGc hGb
  let g := fun t => (1+‖F (X t)‖)⁻¹
  have hgc : Continuous g :=
    (continuous_const.add (hF.comp hc).norm).inv₀
      (fun t => (show 0 < 1+‖F (X t)‖ by positivity).ne')
  have hp (t) : 0 < g t := by unfold g; positivity
  let D := 1+B*(2+‖z‖)
  have hd : 0 < D := by unfold D; positivity
  have hsur : Function.Surjective (prim g) := by
    apply clock_surj hgc hd
    intro s h₁ t ht
    have h₂ : ‖X t - z‖ ≤ 2*s+1 := by
      have hv' := hs t 0
      rw [hx,sub_zero,one_mul] at hv'
      exact hv'.trans ht
    have h₃ : ‖X t‖ ≤ 2*s+1+‖z‖ := by
      calc
        ‖X t‖ = ‖X t - z + z‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add h₂ le_rfl)
    unfold g
    rw [← one_div,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    unfold D
    nlinarith [hg (X t),mul_le_mul_of_nonneg_left h₃ hB.le,
      mul_nonneg (mul_nonneg hB.le (norm_nonneg z)) h₁]
  obtain ⟨θ,h₀,hθ⟩ := invert_clock hgc hp hsur
  refine ⟨X ∘ θ,by simp [h₀,hx],?_⟩
  intro t
  have h := (hv (θ t)).scomp t (hθ t)
  change HasDerivAt (X ∘ θ) ((g (θ t))⁻¹ • (g (θ t) • F (X (θ t)))) t at h
  rw [inv_smul_smul₀ (hp _).ne'] at h
  exact h

open Helmholtz.Concentration Helmholtz.Concentration.Virial

/-- No external ODE existence hypothesis remains in the physical flow. -/
theorem hamiltonian_exists {m : Fn} {C : ℝ} (hm : Bounds m C)
    (hd : ContDiff ℝ 1 m) (x p : Plane) :
    ∃ X P : ℝ → Plane, X 0=x ∧ P 0=p ∧ solves m X P :=
  global_exists linearPeano hm hd x p

#print axioms linearPeano
#print axioms hamiltonian_exists
end Helmholtz.Concentration.Shortening.Rounding.Coarse.Peano
end

