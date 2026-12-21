import WaWindowPath

/-! Lemma 3.1, lines 598–600. Fourier series on a finite interval.
The sole spectral integration parameter here is Parseval's identity
for continuous Hilbert-space data, with the interval length unnormalized. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ComplexConjugate RealInnerProductSpace
namespace Helmholtz.WaveWindow.Control

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [InnerProductSpace ℝ X] [IsScalarTower ℝ ℂ X]   [CompleteSpace X]
variable {G : Relation X} {κ T : ℝ} {u v a p q : ℝ → X}

def modulation (ω t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (ω:ℂ) * (t:ℂ))

def omega (T : ℝ) (j : ℤ) := 2*Real.pi*(j:ℝ)/T

def moment (T : ℝ) (j : ℤ) (u : ℝ → X) :=
  ∫ t in -T..0, modulation (omega T j) t • u t

def Parseval (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [InnerProductSpace ℝ X] [IsScalarTower ℝ ℂ X]     [CompleteSpace X] : Prop :=
  ∀ T : ℝ, 0 < T → ∀ u p : ℝ → X, Continuous u → Continuous p →
    HasSum (fun j : ℤ ↦ inner ℝ (moment T j u) (moment T j p))
      (T * ∫ t in -T..0, inner ℝ (u t) (p t))

theorem mod_continuous (ω : ℝ) : Continuous (modulation ω) := by
  unfold modulation
  fun_prop

theorem mod_derivative (ω t : ℝ) :
    HasDerivAt (modulation ω) ((-Complex.I * (ω:ℂ))*modulation ω t) t := by
  have he := ((Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul (-Complex.I*(ω:ℂ))).cexp
  unfold modulation
  simpa [mul_comm] using he

theorem moment_add (T : ℝ) (j : ℤ) (hu : Continuous u) (hp : Continuous p) :
    moment T j (u+p) = moment T j u + moment T j p := by
  simp only [moment,Pi.add_apply,smul_add]
  erw [intervalIntegral.integral_add
    (((mod_continuous (omega T j)).smul hu).intervalIntegrable _ _)
    (((mod_continuous (omega T j)).smul hp).intervalIntegrable _ _)]
  rfl

theorem moment_derivative (T : ℝ) (j : ℤ) (h : ∀ t, HasDerivAt u (v t) t)
    (hu : Continuous u) (hv : Continuous v) (hl : u (-T) = 0) (hr : u 0 = 0) :
    moment T j v = (Complex.I * (omega T j:ℂ)) • moment T j u := by
  let ω := omega T j
  let c := Complex.I * (ω:ℂ)
  let f := fun t ↦ modulation ω t • u t
  let g := fun t ↦ modulation ω t • v t
  have hf : Continuous f := (mod_continuous ω).smul hu
  have hg : Continuous g := (mod_continuous ω).smul hv
  have hd (t : ℝ) : HasDerivAt f (g t - c • f t) t := by
    simpa only [f,g,c,neg_mul,neg_smul,mul_smul,sub_eq_add_neg,add_comm] using!
      (mod_derivative ω t).smul (h t)
  have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=-T) (b:=0) (f:=f) (f':=fun t ↦ g t - c • f t)
    (fun t _ ↦ hd t) ((hg.sub (hf.const_smul c)).intervalIntegrable _ _)
  erw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _)
    ((hf.const_smul c).intervalIntegrable _ _),intervalIntegral.integral_smul,
    show f 0 = 0 by simp [f,hr],show f (-T) = 0 by simp [f,hl],sub_zero] at h₁
  exact sub_eq_zero.mp h₁

theorem moment_in_core (h : Flight G u v a p q) (T : ℝ) (j : ℤ) :
    G (moment T j (clip T u)) (moment T j (clip T p)) := by
  let f := fun t ↦ modulation (omega T j) t * (bump T t:ℂ)
  have hf : Continuous f := by
    have he := mod_continuous (omega T j)
    unfold f bump
    fun_prop
  have hs (r : ℝ) (x : X) : (r:ℂ) • x = r • x := algebraMap_smul ℂ r x
  simpa only [moment,clip,f,mul_smul,hs] using h.integrate f hf (-T) 0

#print axioms mod_continuous
#print axioms mod_derivative
#print axioms moment_add
#print axioms moment_derivative
#print axioms moment_in_core
end Helmholtz.WaveWindow.Control
end
