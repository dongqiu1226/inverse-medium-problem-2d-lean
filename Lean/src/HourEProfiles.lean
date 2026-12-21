import HourEShift

/-! The high-frequency part of FieldFamilies is uniform over both
profiles. No chord, ray remainder, or exceptional area data remain. -/
noncomputable section
namespace Helmholtz.P1S5Flow.Perturb
open Set MeasureTheory Filter Helmholtz.Data Metric
open Helmholtz.Simple.OpticalVariation (disk)
open Helmholtz.Concentration.Lines.Endpoint
open Helmholtz.Concentration.P1S5Geometry
open Helmholtz.P1ChordArea (Pair)
open scoped Real ContDiff
set_option maxHeartbeats 2200000

variable {B N m a M A C β ε : ℝ} {l : ℕ} {f : Plane → ℝ} {v w : Helmholtz.Data.Medium}

def lineCostE (B M : ℝ) := (2*B)*(1+M)

theorem oscillatoryE_line (hB : 1/2 < B) (hn : 0 < N) (ha : 0 < a) (hm : 0 < M)
    (hg : curvatureBoundE M) (x : Pair) :
    |chordTerm B N m a (oscillatory N) x| ≤
      lineCostE B M * a * N^(-(m+0)) * envelopeE B N x := by
  let p := circlePoint B x.1
  let q := circlePoint B x.2
  have hb : 0 < B := by linarith
  have hl : ‖q-p‖ ≤ 2*B := (norm_sub_le q p).trans (by
    unfold p q; rw [circlePoint_norm hb,circlePoint_norm hb]; linarith)
  have henv : 0 ≤ envelopeE B N x := Real.sqrt_nonneg _
  have hcost : 0 ≤ lineCostE B M := by unfold lineCostE; positivity
  change |a*N^(-m)*‖q-p‖*(∫ t in (0:ℝ)..1, oscillatory N (segE p q t))| ≤ _
  rw [add_zero]
  rcases segE_window hB hg N x with h|h
  · have hw : windowE (N*Real.sin (angleE B x.1 x.2)) ≤ envelopeE B N x := by
      rw [← envelopeE_sq]
      have hh : envelopeE B N x^2 ≤ 1 := (envelopeE_sq _ _ _).le.trans (windowE_le _)
      nlinarith [sq_nonneg (envelopeE B N x-1)]
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ a*N^(-m)*‖q-p‖)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) (h.trans
      (mul_le_mul_of_nonneg_left hw (by positivity))) (abs_nonneg _) (by positivity)).trans_eq ?_
    unfold lineCostE
    ring
  · change q=p at h
    rw [h,sub_self,norm_zero,mul_zero,zero_mul,abs_zero]
    positivity

def oscillatoryProfileE (hB : 1/2 < B) (hn : 1 ≤ N) (ha : 0 < a) (hm : 0 < M)
    (hg : curvatureBoundE M) {D : ℝ} (hd : 0 ≤ D)
    (size : max (twoSize v) (twoSize w) ≤ C*a*N^(2-m))
    (shift : ∀ᵐ x ∂observedMeasure B,
      |(arcDistance B v x - arcDistance B w x)-chordTerm B N m a (oscillatory N) x| ≤ D*N^(2-2*m))
    (cost : 2*(lineCostE B M)^2*massCostE B ≤ C^2)
    (error : 2*D^2*(observedMeasure B).real univ ≤ C^2) :
    ChordProfile B N m 0 a C (oscillatory N) v w := by
  have hb : 0 < B := by linarith
  obtain ⟨hi,hj⟩ := envelopeE_mass hb hn
  exact ⟨envelopeE B N,lineCostE B M,D,massCostE B,by unfold lineCostE; positivity,hd,
    by unfold massCostE rowCostE; positivity,size,
    Eventually.of_forall (oscillatoryE_line hB (zero_lt_one.trans_le hn) ha hm hg),
    shift,hi,hj,cost,error⟩

theorem scaledE_pair (hB : 1/2 < B) (hn : 1 ≤ N) (ha : 0 < a) (ha' : a ≤ 1)
    (hm : 5 ≤ (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1)
    (hA : 0 < A) (hC : 3*A ≤ C) (hu : a ≤ allowedAmplitude l ε A)
    (hf : scaled f (l+1) A N⁻¹ 0) (hs : tsupport f ⊆ disk (1/2))
    (h₁ : v.n = signed f N a ((l:ℝ)+β)) (h₂ : w.n = signed f N (-a) ((l:ℝ)+β)) :
    let r := (l:ℝ)+β
    max (twoSize v) (twoSize w) ≤ C*a*N^(2-r) ∧
    ∀ᵐ x ∂observedMeasure B, |(arcDistance B v x-arcDistance B w x)-chordTerm B N r a f x|
      ≤ shiftCostE B A*N^(2-2*r) := by
  have hp := zero_lt_one.trans_le hn
  have hl : 2 ≤ l := by exact_mod_cast (by linarith : (2:ℝ) ≤ l)
  have hpow (t : ℝ) : (N⁻¹)^t = N^(-t) := by rw [Real.inv_rpow hp.le,Real.rpow_neg hp.le]
  constructor
  · obtain ⟨x,_,y,_,hx,hy,hxy,_⟩ := hf.signed_pair hs (inv_pos.mpr hp)
      (inv_le_one_of_one_le₀ hn) hA ha hu hb hv hl
    rw [hpow] at hx hy hxy
    have ux : v.n = x.n := h₁.trans hx.symm
    have wy : w.n = y.n := h₂.trans hy.symm
    have he : max (twoSize v) (twoSize w) ≤ (3*A)*a*N^(2-((l:ℝ)+β)) := by
      unfold twoSize
      rw [ux,wy,mul_assoc (3:ℝ) A a,mul_comm A a,← neg_sub ((l:ℝ)+β) 2]
      exact hxy
    exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC ha.le)
      (by positivity))
  · have hc : ContDiff ℝ 1 f := hf.1.of_le (by norm_cast; omega)
    have hg (x : Plane) : ‖fderiv ℝ f x‖ ≤ A*N := by
      have hh := hf.2 1 (by omega) x
      rw [norm_iteratedFDeriv_one,hpow,Nat.cast_one,zero_sub,neg_neg,Real.rpow_one] at hh
      exact hh
    have hd (x : Plane) : a*|f x| ≤ 1/2 := by
      have h := (le_min_iff.mp ((le_div_iff₀ hA).mp hu)).1
      have hx := hf.bound x
      rw [Real.rpow_zero,mul_one] at hx
      exact (mul_le_mul_of_nonneg_left hx ha.le).trans h
    exact Eventually.of_forall (pairE_shift hB hn (by linarith) ha ha' hc hg hs hd h₁ h₂)

def BothChordsE (B C m a N : ℝ) : Prop :=
  (∀ v w : Helmholtz.Data.Medium, v.n = signed (oscillatory N) N a m →
    w.n = signed (oscillatory N) N (-a) m →
    Nonempty (ChordProfile B N m 0 a C (oscillatory N) v w)) ∧
  (∀ v w : Helmholtz.Data.Medium, v.n = signed (localized N) N a m →
    w.n = signed (localized N) N (-a) m →
    Nonempty (ChordProfile B N m 1 a C (localized N) v w))

theorem bothChordsE_uniform (hB : 1/2 < B) (hm : 5 ≤ (l:ℝ)+β)
    (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε) :
    ∃ C₀ b : ℝ, 0 < C₀ ∧ 0 < b ∧ ∀ C : ℝ, C₀ ≤ C → ∀ a : ℝ, 0 < a → a ≤ b →
      ∀ N : ℝ, 1 ≤ N → BothChordsE B C ((l:ℝ)+β) a N := by
  have hp : 0 < B := by linarith
  obtain ⟨A,hA,hf⟩ := profile_scales (l+1)
  obtain ⟨M,hM,hg⟩ := curvatureBoundE_exists
  let D := shiftCostE B A
  let L := 2*(lineCostE B M)^2*massCostE B
  let T := 128*π^2*B
  let E := 2*D^2*(observedMeasure B).real univ
  let C₀ := max (3*A) (max (Real.sqrt L) (max (Real.sqrt T) (Real.sqrt E)))
  have hD : 0 ≤ D := by unfold D shiftCostE; positivity
  refine ⟨C₀,min 1 (allowedAmplitude l ε A),
    lt_of_lt_of_le (by positivity : 0 < 3*A) (le_max_left _ _),
    lt_min zero_lt_one (allowedAmplitude_pos l he hA),?_⟩
  intro C hc a ha ha' N hn
  obtain ⟨hC,ht⟩ := max_le_iff.mp hc
  obtain ⟨hl,ht⟩ := max_le_iff.mp ht
  obtain ⟨ht,hE⟩ := max_le_iff.mp ht
  obtain ⟨ha₁,ha₂⟩ := le_min_iff.mp ha'
  obtain ⟨h₀,h₁⟩ := hf N hn
  constructor
  · intro v w h₃ h₄
    obtain ⟨sz,sh⟩ := scaledE_pair hB hn ha ha₁ hm hb hv hA hC ha₂ h₀
      (oscillatory_support N) h₃ h₄
    exact ⟨oscillatoryProfileE hB hn ha hM hg hD sz sh
      (Real.sqrt_le_iff.mp hl).2 (Real.sqrt_le_iff.mp hE).2⟩
  · intro v w h₃ h₄
    obtain ⟨sz,sh⟩ := scaledE_pair hB hn ha ha₁ hm hb hv hA hC ha₂ h₁
      (localized_support hn) h₃ h₄
    exact ⟨localizedProfile hp (zero_lt_one.trans_le hn) ha hD sz sh
      (Real.sqrt_le_iff.mp ht).2 (Real.sqrt_le_iff.mp hE).2⟩

end Helmholtz.P1S5Flow.Perturb
end
