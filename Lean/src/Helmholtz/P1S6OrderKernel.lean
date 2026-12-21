import Helmholtz.P1S6OrderedReduction

/-! Lemma 6.2, lines 2310–2332. Class C. The path expansion is a continuous angular kernel. The HS bound therefore follows from a uniform two-angle bound without selecting L² representatives. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone


local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable (M : Model ℂ) (A : Op ℂ LocalOp) (F : LocalOp) (t N : ℝ)

theorem star_cont : Continuous (fun v : Waves area => star v) := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm,dist_eq_norm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (star u) (star v),Lp.coeFn_sub u v,
    Lp.coeFn_star u,Lp.coeFn_star v] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,h₃,h₄]
  simp
  rw [← map_sub,Complex.norm_conj]

theorem bilinear_cont : Continuous (fun x : Waves area × Waves area => bilinear x.1 x.2) := by
  have he (u v : Waves area) : bilinear u v = inner ℂ (star u) v := by
    rw [bilinear,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_star u] with z hz
    rw [hz,RCLike.inner_apply]
    simp [mul_comm]
  simp_rw [he]
  exact (star_cont.comp continuous_fst).inner continuous_snd

theorem path_cont (L : List (Model ℂ)) :
    Continuous (fun u => pathAt M F N u L) := by
  induction L with
  | nil => simp only [pathAt,lastSource];exact continuous_id
  | cons P L ih =>
    cases L with
    | nil =>
      simp only [pathAt,lastSource,emit]
      exact (waveOp area coordinates P N).continuous
    | cons Q L =>
      refine (ih.comp ((R M F).continuous.comp (waveOp area coordinates P N).continuous)).congr ?_
      intro u
      change pathAt M F N (R M F (waveOp area coordinates P N u)) (Q::L) = _
      unfold pathAt
      conv_rhs => rw [lastSource]
      rfl

variable {ι : Type} (p : Slice ℂ) (P : ι → Model ℂ) (z : ℂ)

theorem weight_cont (L : List ι) :
    Continuous (fun θ : Angle × Angle => pathWeight M A F t N θ.2 θ.1 p P z L) := by
  have ht : Continuous (total M F t) :=
    (beam t⁻¹).continuous.add ((R M F).continuous.comp
      ((baseOp area coordinates M).continuous.comp (beam t⁻¹).continuous))
  have hp := (realOp A t p).continuous.comp ht
  exact (continuous_const (y:=(t^2)⁻¹)).smul ((continuous_const (y:=z)).mul (bilinear_cont.comp
    ((ht.comp continuous_fst).prodMk ((path_cont M F N (L.map P)).comp (hp.comp continuous_snd)))))

def pathKernel (S : Finset (List ι)) : Kernel Angle :=
  ContinuousMap.curry (⟨fun θ => ∑ L ∈ S, pathWeight M A F t N θ.2 θ.1 p P z L,
    continuous_finsetSum _ (fun L _ => weight_cont M A F t N p P z L)⟩ : C(Angle × Angle,ℂ))


#print axioms star_cont
#print axioms bilinear_cont
#print axioms path_cont
#print axioms weight_cont
#print axioms pathKernel
end Cone
end Helmholtz.Instability.P1HS

