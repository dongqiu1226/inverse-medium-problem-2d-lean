import Helmholtz.P1S6PatchEmitter

/-! Lemma 6.2, lines 2310–2332. Class C. Polynomially bounded and negligible arrays remain so under arbitrary finite products of physical resolvents and signed patch multipliers. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap
open scoped ContDiff InnerProduct ComplexConjugate
namespace Helmholtz.Instability.P1HS

open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model Filter
open scoped Real
namespace Cone

open Hankel
variable (M : Model ℂ) (lee : LeeFlow (Phase ℂ))
  {t : ℕ → ℝ} {χ : ContDiffBump (0:ℂ)} {K : Mask ℂ} {B : ℂ → ℂ}
  {F : ℕ → LocalOp} {u : ℕ → Waves area} {A : Op ℂ LocalOp}
variable {e d : ℂ} {a b w c σ l : ℝ}
variable {N : ℕ → ℝ}

def train (F : ℕ → LocalOp) (N : ℕ → ℝ) (u : ℕ → Waves area) (L : List (Model ℂ)) :=
  L.foldl (fun v P => respond M F (emit P N v)) u

theorem train_append (L H : List (Model ℂ)) :
    train M F N u (L++H) = train M F N (train M F N u L) H := by
  simp only [train,List.foldl_append]

theorem respond_moderate (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ 1) (hg : ∀ i, GPSDirect (t i) (F i))
    (hm : Moderate t u) : Moderate t (respond M F u) :=
  hm.act (R:=fun i => R M (F i)) ht (d:=1) (by norm_num : (0:ℝ) ≤ 93)
    (fun i => by rw [pow_one];exact (background_eq M bg hb (ht i) (ht' i) (hg i)).2)

theorem respond_negligible (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ 1) (hg : ∀ i, GPSDirect (t i) (F i))
    (hu : Negligible t u) : Negligible t (respond M F u) := by
  intro d
  obtain ⟨C,hC⟩ := hu (d+1)
  refine ⟨93*C,?_⟩
  filter_upwards [hC] with i hi
  have h := ht i
  have hr := (background_eq M bg hb h (ht' i) (hg i)).2
  refine ((R M (F i)).le_opNorm _).trans ((mul_le_mul hr hi (norm_nonneg _) (by positivity)).trans_eq ?_)
  rw [pow_succ]
  field_simp

theorem emit_negligible (P : Model ℂ) (N : ℕ → ℝ) (hu : Negligible t u) :
    Negligible t (emit P N u) := by
  obtain ⟨z,hz⟩ := P.sc.continuous.norm.exists_forall_ge_of_hasCompactSupport P.cc.norm
  intro d
  obtain ⟨C,hC⟩ := hu d
  refine ⟨‖P.χ z‖*C,?_⟩
  filter_upwards [hC] with i hi
  have hb : ‖waveOp area coordinates P (N i)‖ ≤ ‖P.χ z‖ := by
    apply pointwise_bound area _ (norm_nonneg _)
    intro y
    change ‖(P.Q (N i) (coordinates y):ℂ)‖ ≤ _
    rw [Complex.norm_real,Q,ripple,norm_mul,Real.norm_eq_abs (Real.cos _)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans (hz _)
  rw [mul_assoc]
  exact ((waveOp area coordinates P (N i)).le_opNorm _).trans
    (mul_le_mul hb hi (norm_nonneg _) (norm_nonneg _))

theorem train_negligible (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ 1) (hg : ∀ i, GPSDirect (t i) (F i))
    (N : ℕ → ℝ) (hu : Negligible t u) (L : List (Model ℂ)) :
    Negligible t (train M F N u L) := by
  induction L generalizing u with
  | nil => exact hu
  | cons P L ih => exact ih (respond_negligible M bg hb ht ht' hg (emit_negligible P N hu))

theorem train_cone (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (ht : ∀ i, 0 < t i) (ht' : ∀ i, t i ≤ 1) (hl : Tendsto t atTop (𝓝 0)) (ha : StrictAnti t)
    (hn : Tendsto (fun i => t i * N i) atTop (𝓝 0))
    (hk : Realizes volume (density χ) K) (hr : 2*π*χ.rOut ≤ 1/32)
    (hw : WeylTest coordinates K A) (hz : ZeroEstimate A) (hp : LocalPrinciple A lee)
    (hL : Localization A) (hB : Outgoing B) (hu : Fundamental B)
    (hf : ∀ i, Represents area (F i) (radial coordinates (t i) B))
    (hg : ∀ i, GPSDirect (t i) (F i))
    (hs : M.Channel e d a b w c) (hσ : |σ| = 1) (hlc : c ≤ l)
    (hm : Moderate t u) (hd : Directional M A t u e d a b w σ l)
    (L : List (Model ℂ)) (hL' : ∀ P ∈ L, PatchInside e d a b w P) :
    Moderate t (train M F N u L) ∧ Directional M A t (train M F N u L) e d a b w σ l := by
  induction L generalizing u with
  | nil => exact ⟨hm,hd⟩
  | cons P L ih =>
    have hh := direction_step M lee bg hb ht ht' hl ha hn hk hr hw hz hp hL hB hu hf hg hs hσ hlc P (hL' P (by simp)) hm hd
    exact ih (respond_moderate M bg hb ht ht' hg (wave_mod P N ht hm)) hh
      (fun Q hQ => hL' Q (List.mem_cons_of_mem _ hQ))


#print axioms train
#print axioms train_append
#print axioms respond_moderate
#print axioms respond_negligible
#print axioms emit_negligible
#print axioms train_negligible
#print axioms train_cone
end Cone
end Helmholtz.Instability.P1HS

