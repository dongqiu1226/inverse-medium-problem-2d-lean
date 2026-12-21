import WindowUndamped

/-!
Lemma 4.3. From the signed jump to an undamped finite-time formula
for a moving spectral test. Both the evolution and the compact
spectral multiplier are constructed in the fixed spectral model.
-/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone

open Set MeasureTheory Filter
open scoped Topology ContDiff

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]

def remPair (U R : ℝ → Op) (σ h ε T : ℝ) (w : ℝ → ℂ)
    (f g : Signal) (k : ℝ) :=
  w k * inner ℂ g (R k f - timePiece U σ h k ε 0 T f)

def shortJump (Up Um : ℝ → Op) (h ε T a b : ℝ) (w : ℝ → ℂ)
    (f g : Signal) :=
  jumpScale * (shortAverage Up 1 h ε T a b w f g -
    shortAverage Um (-1) h ε T a b w f g)

theorem combine_signs {a b h ε T H : ℝ} {w : ℝ → ℂ} {f g : Signal}
    {Up Um Rp Rm : ℝ → Op}
    (hp : IntegrableOn (remPair Up Rp 1 h ε T w f g) (Ioc a b))
    (hm : IntegrableOn (remPair Um Rm (-1) h ε T w f g) (Ioc a b))
    (bp : ‖∫ k in Ioc a b, remPair Up Rp 1 h ε T w f g k‖ ≤ H)
    (bm : ‖∫ k in Ioc a b, remPair Um Rm (-1) h ε T w f g k‖ ≤ H)
    (ip : IntegrableOn (fun k => w k * inner ℂ g
      (timePiece Up 1 h k ε 0 T f)) (Ioc a b))
    (im : IntegrableOn (fun k => w k * inner ℂ g
      (timePiece Um (-1) h k ε 0 T f)) (Ioc a b)) :
    ‖jumpIntegral w a b Rp Rm f g - shortJump Up Um h ε T a b w f g‖ ≤
      ‖jumpScale‖ * (H+H) := by
  let p := remPair Up Rp 1 h ε T w f g
  let m := remPair Um Rm (-1) h ε T w f g
  let s := fun k => w k * inner ℂ g (timePiece Up 1 h k ε 0 T f)
  let t := fun k => w k * inner ℂ g (timePiece Um (-1) h k ε 0 T f)
  have haux : jumpIntegral w a b Rp Rm f g =
      jumpScale * ((∫ k in Ioc a b, p k - m k) + ∫ k in Ioc a b, s k - t k) := by
    have hsum := integral_add (hp.sub hm) (ip.sub im)
    simp only [Pi.sub_apply] at hsum
    rw [← hsum,← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    change w k * inner ℂ g (jump (Rp k) (Rm k) f) =
      jumpScale * ((p k - m k) + (s k - t k))
    simp only [p,m,s,t,remPair,jump,inner_smul_right,inner_sub_right]
    ring
  rw [haux,integral_sub hp hm,integral_sub ip im]
  have he : shortJump Up Um h ε T a b w f g =
      jumpScale * ((∫ k in Ioc a b, s k) - ∫ k in Ioc a b, t k) := rfl
  rw [he,mul_add,add_sub_cancel_right,norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add bp bm)) (norm_nonneg _)


/-- Fix the derivative losses and T₀ before the requested order. The
two-sign estimate for every spectral measure in this class is uniform
in the model, h and the terminal time T≥T₀. -/
theorem spectral_time_cut.{u,v} {ι : Type v} {a b T₀ δ ρ : ℝ}
    (ht₀ : 0 < T₀) (hab : a < b) (hδ : δ < 1)
    (w : ι → ℝ → ℝ → ℂ)
    (smooth : ∀ i h, 0 < h → h ≤ 1 → ContDiff ℝ ∞ (w i h))
    (supp : ∀ i h, 0 < h → h ≤ 1 → tsupport (w i h) ⊆ Ioo a b)
    (bd : ∀ j : ℕ, ∃ B : ℝ, 0 < B ∧
      ∀ i h, 0 < h → h ≤ 1 →
        (∫ k in Ioc a b, ‖energyDerivative (w i h) j k‖) ≤
          B*h^(-(δ*(j:ℝ)+ρ))) :
    ∀ M : ℝ, 0 < M → ∃ C : ℝ, 0 < C ∧ ∀ i : ι,
      ∀ {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [SFinite ν],
      ∀ (Φ : Coordinates ν) (E : Ξ → ℝ), Function.Surjective Φ → Measurable E →
      ∀ h T : ℝ, 0 < h → h ≤ 1 → T₀ ≤ T →
      ∀ (Up Um : ℝ → Op) (P : Op),
        (∀ t, Mult Φ (phase E (1*t) h) (Up t)) →
        (∀ t, Mult Φ (phase E (-1*t) h) (Um t)) →
        Mult Φ (fun x => w i h (E x)) P →
        ∀ f g : Signal, ‖inner ℂ g (P f) - shortJump Up Um h 0 T a b (w i h) f g‖ ≤
          C*h^M*‖f‖*‖g‖ := by
  intro M hM
  obtain ⟨C,hC,bound⟩ := moving_energy.{u,v} (ρ := ρ)
    ht₀ hab.le hδ w smooth supp bd M hM
  refine ⟨‖jumpScale‖*(2*C)+1,by positivity,?_⟩
  intro i Ξ inst ν hν Φ E onto hE h T hh hs ht Up Um P ep em hp f g
  obtain ⟨Rp,hp'⟩ := spectral_resolvents onto hE (σ := 1) (by norm_num)
  obtain ⟨Rm,hm'⟩ := spectral_resolvents onto hE (σ := -1) (by norm_num)
  have hw := (smooth i h hh hs).continuous
  have hT := ht₀.le.trans ht
  have cp := full_continuity onto hE ep f
  have cm := full_continuity onto hE em f
  have hj := weighted_stone hE hab hw (supp i h hh hs) Rp Rm hp' hm' hp f g
  have hp₀ := short_undamped ep (by norm_num) hh hT hw cp g a b
  have hm₀ := short_undamped em (by norm_num) hh hT hw cm g a b
  have hshort : Tendsto (fun ε => shortJump Up Um h ε T a b (w i h) f g)
      (𝓝[>] 0) (𝓝 (shortJump Up Um h 0 T a b (w i h) f g)) :=
    tendsto_const_nhds.mul (hp₀.sub hm₀)
  apply le_of_tendsto (hj.sub hshort).norm
  filter_upwards [self_mem_nhdsWithin] with ε he
  have hε : 0 < ε := he
  obtain ⟨ip,bp⟩ := bound i Φ E onto hE 1 h ε T (by norm_num)
    hh hs hε ht Up (Rp ε) ep (hp' ε hε) f g
  obtain ⟨im,bm⟩ := bound i Φ E onto hE (-1) h ε T (by norm_num)
    hh hs hε ht Um (Rm ε) em (hm' ε hε) f g
  have jp := short_integrable (a := a) (b := b) ep (by norm_num) hh hT hε.le hw cp g
  have jm := short_integrable (a := a) (b := b) em (by norm_num) hh hT hε.le hw cm g
  refine (combine_signs (Up := Up) (Um := Um) (Rp := Rp ε) (Rm := Rm ε)
    (f := f) (g := g) (w := w i h) (h := h) (ε := ε) (T := T)
    ip im bp bm jp jm).trans ?_
  have hj' : 0 ≤ h^M * ‖f‖ * ‖g‖ := by positivity
  nlinarith only [hj']

/-- Construction in the spectral representation for a fixed h.
No individual realization of a resolvent multiplier is required
as an input of spectral_time_cut. -/
theorem frequency_operators {Φ : Coordinates μ} {E : Ω → ℝ}
    (onto : Function.Surjective Φ) (hE : Measurable E) {a b : ℝ} (hab : a ≤ b)
    {w : ℝ → ℂ} (hw : Continuous w) (hs : tsupport w ⊆ Ioo a b) (h : ℝ) :
    ∃ (Up Um : ℝ → Op) (P : Op),
      (∀ t, Mult Φ (phase E (1*t) h) (Up t)) ∧
      (∀ t, Mult Φ (phase E (-1*t) h) (Um t)) ∧
      Mult Φ (fun x => w (E x)) P := by
  obtain ⟨B,hb,hbound⟩ := test_bound hab hw hs
  obtain ⟨P,_,hp⟩ := spectral_multiplier Φ onto (hw.measurable.comp hE)
    hb.le (fun x => hbound (E x))
  obtain ⟨Up,ep⟩ := spectral_flow onto hE 1 h
  obtain ⟨Um,em⟩ := spectral_flow onto hE (-1) h
  exact ⟨Up,Um,P,ep,em,hp⟩

#print axioms combine_signs
#print axioms spectral_time_cut
#print axioms frequency_operators

end Helmholtz.Nontrapping.WindowCommutators.Stone
end
