import RaySupport
import Helmholtz.RayLinearization

/-!
Lemma 5.5, lines 1667–1684. Classification C.
Closedness of localized derivative tests and recovery from L² injectivity.
The identities below are only required on genuine supported L² functions,
not on arbitrary distributional limits.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayCompactness
open Helmholtz.Data MeasureTheory Set Filter
open scoped Topology

/-- In H⁻¹ coordinates T is multiplication by ω=n⁻¹ᐟ⁴. Interior denotes
the differentiated localized remainder, exterior the off-support part
of the differentiated Riesz potential. Constants and the Fourier phase
are absorbed into the choice of real tests. This geometric identity still
requires proof. No norm estimate or conclusion on a nullspace occurs here. -/
def LocalDerivativeTests {r : ℝ} (N : Test r → State) (T : State →L[ℝ] State)
    (near far : Fin 2 → State →L[ℝ] State) : Prop :=
  ∀ j : Fin 2, ∃ V : Set State, Dense V ∧ ∀ k ∈ V, ∃ i : Test r,
    ∀ v : Contrast, Supported v →
      inner ℝ ((dirFactor j).op (T (down v))) k =
        inner ℝ (low.op (near j (down v) + far j (down v))) k +
        inner ℝ (down v) (N i)

theorem recover_directions {r : ℝ} {N : Test r → State} {T : State →L[ℝ] State}
    {near far : Fin 2 → State →L[ℝ] State}
    (ht : LocalDerivativeTests N T near far)
    {z : State} (hz : z ∈ Limits) (hn : ∀ i, inner ℝ z (N i) = 0) :
    ∀ j, (dirFactor j).op (T z) = low.op (near j z + far j z) := by
  intro j
  obtain ⟨V,hV,hk⟩ := ht j
  apply sub_eq_zero.mp
  apply hV.eq_zero_of_inner_left ℝ
  intro k h
  obtain ⟨i,hi⟩ := hk k h
  let G := fun y : State => inner ℝ ((dirFactor j).op (T y)) k
  let H := fun y : State =>
    inner ℝ (low.op (near j y + far j y)) k + inner ℝ y (N i)
  have hG : Continuous G := by unfold G; fun_prop
  have hH : Continuous H := by unfold H; fun_prop
  have he : G z = H z := by
    refine pass_identity G H hG hH ?_ ?_ hi hz
    · intro c v
      simp only [G,map_smul,real_inner_smul_left]
    · intro c v
      simp only [H,map_smul,← smul_add,real_inner_smul_left,mul_add]
  unfold G H at he
  rw [hn i,add_zero] at he
  rw [inner_sub_left,he,sub_self]

/-- This only requires the inverse multiplier to preserve the Fourier
image of L². H¹ bootstrapping is unnecessary if L² injectivity is known. -/
theorem recover_physical {r : ℝ} {N : Test r → State} {T M : State →L[ℝ] State}
    {near far : Fin 2 → State →L[ℝ] State}
    (hd : ExteriorDensity)
    (hleft : Function.LeftInverse M T) (hM : MapsTo M (range low.op) (range low.op))
    (ht : LocalDerivativeTests N T near far)
    {z : State} (hz : z ∈ Limits) (hn : ∀ i, inner ℝ z (N i) = 0) :
    ∃ v : Contrast, Supported v ∧ down v = z := by
  have hw := reconstruct_directions (T z) (fun j => near j z + far j z)
    (recover_directions ht hz hn)
  have hmem : T z ∈ range low.op := ⟨_,hw.symm⟩
  have hz' : z ∈ range low.op := by simpa only [hleft z] using hM hmem
  obtain ⟨w,rfl⟩ := hz'
  obtain ⟨v,hv,he⟩ := support_recovery hd hz
  exact ⟨v,hv,by rw [← low_freq,he]⟩

/-- Every supported H¹ approximation supplied by DiscDensity also gives
an L² approximation. It is not assumed that every L² sample lies in H¹. -/
def SmoothL2Density : Prop :=
  ∀ v : Contrast, Supported v → v ∈ closure (range (fun i : Test 1 => i.val))

theorem zero_from_tests {b r : ℝ} (hr : 1 < r)
    {J : Contrast → InData b} {N : Test r → State}
    (hd : SmoothL2Density) (hJ : ContinuousOn J {v | Supported v})
    (hp : ∀ v : Contrast, Supported v → ∀ i : Test r,
      inner ℝ (down v) (N i) = inner ℝ (J v) (J i.val))
    {v : Contrast} (hv : Supported v) (hn : ∀ i, inner ℝ (down v) (N i) = 0) :
    J v = 0 := by
  obtain ⟨x,hx,hlim⟩ := mem_closure_iff_seq_limit.mp (hd v hv)
  have ht : Tendsto x atTop (𝓝[{u | Supported u}] v) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall ?_⟩
    intro j
    obtain ⟨i,hi⟩ := hx j
    rw [← hi]
    exact test_supported i
  have hzero (j : ℕ) : inner ℝ (J v) (J (x j)) = 0 := by
    obtain ⟨i,hi⟩ := hx j
    rw [← hi]
    exact (hp v hv (enlarge hr i)).symm.trans (hn _)
  have hh : Tendsto (fun j => inner ℝ (J v) (J (x j))) atTop
      (𝓝 (inner ℝ (J v) (J v))) :=
    tendsto_const_nhds.inner ((hJ v hv).tendsto.comp ht)
  simp_rw [hzero] at hh
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp (tendsto_nhds_unique hh tendsto_const_nhds)

theorem limit_injective {r b : ℝ} (hr : 1 < r) {J : Contrast → InData b}
    {N : Test r → State} {T M : State →L[ℝ] State}
    {near far : Fin 2 → State →L[ℝ] State}
    (hd : ExteriorDensity) (hs : SmoothL2Density)
    (hleft : Function.LeftInverse M T) (hM : MapsTo M (range low.op) (range low.op))
    (ht : LocalDerivativeTests N T near far)
    (hJ : ContinuousOn J {v | Supported v})
    (hp : ∀ v : Contrast, Supported v → ∀ i : Test r,
      inner ℝ (down v) (N i) = inner ℝ (J v) (J i.val))
    (hi : ∀ v : Contrast, Supported v → J v = 0 → v = 0)
    {z : State} (hz : z ∈ Limits) (hn : ∀ i, inner ℝ z (N i) = 0) :
    z = 0 := by
  obtain ⟨v,hv,rfl⟩ := recover_physical hd hleft hM ht hz hn
  have hv₀ := hi v hv (zero_from_tests hr hs hJ hp hv hn)
  have h₀ : freq 0 = 0 := by
    unfold freq
    rw [show (Complex.ofRealCLM.compLp (0 : Contrast) : State) = 0 from
      map_zero (Complex.ofRealCLM.compLpL 2 volume),FourierTransform.fourier_zero]
  rw [hv₀,← low_freq,h₀,map_zero]

#print axioms recover_directions
#print axioms recover_physical
#print axioms zero_from_tests
#print axioms limit_injective
end Helmholtz.Interfaces.RayCompactness
end
