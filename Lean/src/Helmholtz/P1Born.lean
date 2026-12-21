import Helmholtz.P1AngularJets
import Helmholtz.BornCancellation

/-! Section 6, lines 2281–2312 and 2460–2484, C.
The same disk resolvent and perturbation are used for all directions.
Operator norm smoothness, angular smoothness in the perturbation parameter,
the HS lifting and the order loss are derived, not assumed. -/
noncomputable section
open ContinuousLinearMap MeasureTheory Filter Set
open scoped Topology
namespace Helmholtz.Instability.P1HS

variable {X Y Ω ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace Ω] [CompactSpace Ω]

theorem resolvent_smooth (G : ℝ → X →L[ℝ] X) (Q : X →L[ℝ] X) {U : Set ℝ}
    (hU : IsOpen U)
    (hG : ∀ b ∈ U, ∀ s ∈ U, ∀ x, G s x - G b x = (s-b) • G b (Q (G s x)))
    (n : ℕ) : ContDiffOn ℝ n G U := by
  have hd (b : ℝ) (hb : b ∈ U) : HasDerivAt G (G b * Q * G b) b := by
    apply Original.local_slope G b (fun T => G b * Q * T) (by fun_prop)
      (norm_nonneg (G b * Q)) (fun T => norm_mul_le _ _)
    filter_upwards [hU.mem_nhds hb] with s hs
    ext x
    exact hG b hb s hs x
  have hdiff : DifferentiableOn ℝ G U :=
    fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  induction n with
  | zero => simpa using hdiff.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen hU]
    refine ⟨hdiff, by simp, ?_⟩
    exact ((ih.mul (contDiffOn_const (c := Q))).mul ih).congr
      (fun t ht => (hd t ht).deriv)

def probe (u : C(Ω,X)) (B : C(Ω, X →L[ℝ] ℂ)) (T : X →L[ℝ] X) : Kernel Ω :=
  ContinuousMap.curry (⟨fun z => B z.1 (T (u z.2)), by fun_prop⟩ : C(Ω × Ω, ℂ))

def readout (u : C(Ω,X)) (B : C(Ω, X →L[ℝ] ℂ)) :
    (X →L[ℝ] X) →L[ℝ] Kernel Ω :=
  LinearMap.mkContinuous
    { toFun := probe u B
      map_add' := by intro A D; ext x y; simp [probe]
      map_smul' := by intro r A; ext x y; simp [probe] }
    (‖B‖ * ‖u‖) (by
      intro A
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro x
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro y
      change ‖B x (A (u y))‖ ≤ _
      refine ((B x).le_opNorm _).trans ?_
      calc
        _ ≤ ‖B‖ * (‖A‖ * ‖u‖) :=
          mul_le_mul (B.norm_coe_le_norm x)
            ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
              (u.norm_coe_le_norm y) (norm_nonneg _))) (norm_nonneg _) (norm_nonneg B)
        _ = _ := by ring)

theorem kernel_smooth (G : ℝ → X →L[ℝ] X) (Q M : X →L[ℝ] X)
    (u : C(Ω,X)) (B : C(Ω, X →L[ℝ] ℂ)) (F : ℝ → Kernel Ω)
    {U : Set ℝ} (hU : IsOpen U)
    (hG : ∀ b ∈ U, ∀ s ∈ U, ∀ x, G s x - G b x = (s-b) • G b (Q (G s x)))
    (hF : ∀ t ∈ U, ∀ x y, F t x y = F 0 x y + t • B x (Q (Original.total G Q M (u y) t)))
    (n : ℕ) : ContDiffOn ℝ n F U := by
  have hs := resolvent_smooth G Q hU hG n
  let T := fun t => Q * (1 + G t * (M + t • Q))
  have ht : ContDiffOn ℝ n T U := by
    exact contDiffOn_const.mul (contDiffOn_const.add
      (hs.mul (contDiffOn_const.add (contDiffOn_id.smul contDiffOn_const))))
  have he : ContDiffOn ℝ n (fun t => F 0 + t • readout u B (T t)) U :=
    contDiffOn_const.add (contDiffOn_id.smul ((readout u B).contDiff.comp_contDiffOn ht))
  apply he.congr
  intro t ht'
  ext1 x
  ext1 y
  exact hF t ht' x y

variable [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  (b : HilbertBasis ι ℂ (Waves μ)) [Countable ι]

/-- From actual common incident and testing families and one-step propagation
estimates to the exact OddVariationsGoal in the HS space. The off-axis and
single-step microlocal estimates remain to be proved for the optical medium. -/
theorem odd_of_steps (r : ℕ) (S : ℝ → ℝ → ℝ → Waves μ →L[ℂ] Waves μ)
    (F : ℝ → ℝ → ℝ → Kernel Ω)
    (input : ∀ j : ℕ, 3 ≤ j → ∀ a : ℝ, 0 < a →
      ∃ C E N₀ : ℝ, 1 ≤ C ∧ 0 < E ∧ 1 ≤ N₀ ∧
      ∀ N : ℝ, N₀ ≤ N → ∀ k ∈ Icc (N^2) (N^j),
      ∃ (U : Set ℝ) (G : ℝ → X →L[ℝ] X) (P : ℕ → X →L[ℝ] X)
        (Q M : X →L[ℝ] X) (u : C(Ω,X)) (B : C(Ω, X →L[ℝ] ℂ)),
        IsOpen U ∧ 0 ∈ U ∧ Q = Visits.patchSum (2^r) P ∧
        (∀ b ∈ U, ∀ s ∈ U, ∀ x, G s x - G b x = (s-b) • G b (Q (G s x))) ∧
        (∀ t ∈ U, ∀ x y, F N k t x y =
          F N k 0 x y + t • B x (Q (Original.total G Q M (u y) t))) ∧
        (∀ t ∈ U, ∀ g, ((S N k t - 1) g : Ω → ℂ) =ᵐ[μ]
          fun x => ∫ y, F N k t x y * g y ∂μ) ∧
        (∀ i < 2^r, ‖(P i).comp (G 0)‖ ≤ C * N^(3*j)) ∧
        ∀ x y, ‖B x‖ ≤ C * N^(3*j) ∧
        ∃ (axial : Bool → X) (off : X),
        Original.total G Q M (u y) 0 = axial false + axial true + off ∧
        ∀ n : ℕ, (n+1)%2 = 1 → n+1 < 2*r →
        ‖B x (Q ((((G 0).comp Q)^n) off))‖ ≤ E*N^(-a) ∧
        ∀ rev : Bool, ∃ (seed : Y) (L : ℕ → Y → X) (D J : Y → Y) (z : Y → ℂ),
          Patch.Steps r n rev (G 0) P (B x) (axial rev) seed L D J z (E*N^(-a))) :
    OddVariationsGoal r S (includeHS (Y := Waves μ) b) := by
  have point := Patch.uniform_directional (X := X) (Y := Y) r
    (fun N k (w : Ω × Ω) t => F N k t w.1 w.2) (by
      intro j hj a ha
      obtain ⟨C,E,N₀,hC,hE,h₀,data⟩ := input j hj a ha
      refine ⟨C,E,N₀,hC,hE,h₀,?_⟩
      intro N hn k hk w
      obtain ⟨U,G,P,Q,M,u,B,hU,hz,hQ,hG,hF,_,hP,h⟩ := data N hn k hk
      obtain ⟨hb,ax,off,he,hstep⟩ := h w.1 w.2
      exact ⟨U,G,P,Q,M,u w.2,off,ax,B w.1,hU,hz,hQ,hG,
        fun t ht => hF t ht w.1 w.2,hb,hP,he,hstep⟩)
  intro j hj a ha
  obtain ⟨C,N₀,hC,h₀,hpt⟩ := point j hj a ha
  obtain ⟨_,_,N₁,_,_,_,data⟩ := input j hj a ha
  refine ⟨(μ.real univ + 1)*C, max N₀ N₁, by positivity, h₀.trans (le_max_left _ _), ?_⟩
  intro N hn k hk d hd hd' ho
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  obtain ⟨U,G,P,Q,M,u,B,hU,hz,hQ,hG,hF,hS,_,_⟩ := data N h₂ k hk
  have hs := (kernel_smooth G Q M u B (F N k) hU hG hF d).contDiffAt (hU.mem_nhds hz)
  have hN := zero_lt_one.trans_le (h₀.trans h₁)
  obtain ⟨v,hv,hb⟩ := directional μ b hd hs
    (S := S N k) (by filter_upwards [hU.mem_nhds hz] with t ht using hS t ht)
    (show 0 ≤ C * N^(-a) by positivity) (fun x y => hpt N h₁ k hk (x,y) d hd hd' ho)
  refine ⟨v,hv,hb.trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hC.le) (by positivity)

#print axioms resolvent_smooth
#print axioms kernel_smooth
#print axioms odd_of_steps
end Helmholtz.Instability.P1HS

