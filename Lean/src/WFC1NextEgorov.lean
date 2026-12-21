import WFC1FinishClock

/-! The external off-relation estimate is stated for arbitrary sampled
times. A supremum over the propagation interval is taken only after
bounding the whole family, including the finitely many large scales. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : SphereChart E} {k : ℕ → ℝ} {M : Model ℂ} {«λ₀» : ℝ}
    {Ψ : MicrolocalClass E}

theorem sampled {ι : Type} [Nonempty ι] (g : ℕ → ι → ℝ)
    (hn : ∀ n i, 0 ≤ g n i) (hb : ∀ n, BddAbove (Set.range (g n)))
    (hs : ∀ σ : ℕ → ι, Negligible (scale k) (fun n => g n (σ n))) :
    ∃ η : ℕ → ℝ, Negligible (scale k) η ∧ (∀ m, 0 ≤ η m) ∧ ∀ m i, g m i ≤ η m := by
  let η := fun n => sSup (Set.range (g n))
  have h (n i) : g n i ≤ η n := le_csSup (hb n) (mem_range_self i)
  have hp (n) : 0 ≤ η n := (hn n (Classical.arbitrary ι)).trans (h n _)
  have hex (n) : ∃ i, η n ≤ 2*g n i := by
    by_contra! hbad
    have : η n ≤ η n / 2 := by
      apply csSup_le (range_nonempty _)
      rintro _ ⟨i,rfl⟩
      linarith [hbad i]
    let i := Classical.arbitrary ι
    linarith [hbad i,hn n i]
  choose σ hσ using hex
  refine ⟨η,?_,hp,h⟩
  intro d
  obtain ⟨C,hC⟩ := hs σ d
  refine ⟨2*C,?_⟩
  filter_upwards [hC] with n hn'
  rw [Real.norm_eq_abs,abs_of_nonneg (hn _ _)] at hn'
  rw [Real.norm_eq_abs,abs_of_nonneg (hp _),mul_assoc]
  exact (hσ _).trans (mul_le_mul_of_nonneg_left hn' (by norm_num))

def remainder (S : SphereChart E) (C J B : Family E) (n : ℕ) (s : ℝ) : E →L[ℂ] E :=
  (J n).comp ((S.U s).comp ((C n).comp (ContinuousLinearMap.id ℂ E - B n)))

def OffRelation (S : SphereChart E) (M : Model ℂ) («λ₀» : ℝ) (k : ℕ → ℝ)
    (Ψ : MicrolocalClass E) :=
  ∀ T : ℝ, 0 < T → ∀ C, Band S «λ₀» k C →
    ∀ J B, Ψ.admissible J → Ψ.admissible B →
    (∀ x ∈ Ψ.support J, Trace M «λ₀» T x (Ψ.core B)) →
    ∀ σ : ℕ → Icc 0 T,
    Negligible (scale k) (fun n => remainder S C J B n (σ n).val)

theorem egorov (d : Resolution S) (bg : M.Background)
    (hl : 0 < «λ₀») (off : OffRelation S M «λ₀» k Ψ) : EgorovLaw S M «λ₀» k Ψ := by
  intro T hT C hC J B hJ hB hpath
  letI : Nonempty (Icc 0 T) := ⟨⟨0,left_mem_Icc.mpr hT.le⟩⟩
  let g := fun n (s : Icc 0 T) => ‖remainder S C J B n s.val‖
  have hb (n : ℕ) : BddAbove (Set.range (g n)) := by
    let L := ContinuousLinearMap.id ℂ E - B n
    refine ⟨‖J n‖*(‖C n‖*‖L‖),?_⟩
    rintro _ ⟨s,rfl⟩
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖J n (S.U s.val (C n (L v)))‖ ≤ _
    apply ((J n).le_opNorm _).trans
    rw [d.unitary,mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (((C n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _))) (norm_nonneg _)
  have hs (σ : ℕ → Icc 0 T) : Negligible (scale k) (fun n => g n (σ n)) := by
    have hr := off T hT C hC J B hJ hB
      (fun x hx => trace_of_path bg hl hT (hpath x hx)) σ
    intro r
    simpa only [Helmholtz.Instability.P1Flow.Small,g,norm_norm] using hr r
  obtain ⟨η,hη,hp,hb'⟩ := sampled g (fun _ _ => norm_nonneg _) hb hs
  refine ⟨η,hη,hp,?_⟩
  intro n s h v
  exact ((remainder S C J B n s).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hb' n ⟨s,h⟩) (norm_nonneg _))

#print axioms egorov
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
