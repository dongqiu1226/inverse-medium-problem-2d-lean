import Helmholtz.P1S5ShiftMode

/-!
Class C. Lemma 5.9, source/main.tex 3102–3112.
A direct shift calculation gives the constant first energy without
assuming any eikonal identity or interchange of a spatial gradient
with an angular Fourier series.
-/
noncomputable section
namespace Helmholtz.P1S5Angular
open MeasureTheory AddCircle Real
open scoped Classical ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1450000

variable {X X' Y Y' b : Wave}

theorem coeff_scale (a : ℂ) (v : Wave) (l : ℤ) :
    fourierCoeff (a • v : Wave) l = a*fourierCoeff v l :=
  map_smul (extract l) a v

theorem coeff_add (u v : Wave) (l : ℤ) :
    fourierCoeff (u+v : Wave) l = fourierCoeff u l + fourierCoeff v l :=
  map_add (extract l) u v

theorem projected_polarization (hx : Graph X X') (hy : Graph Y Y') (a : ℂ) (k l : ℤ)
    (he : X + a • Y = a • (tone k * b)) :
    fourierCoeff (project true X + a • project true Y : Wave) l =
      if 0 < l then a * fourierCoeff b (l-k) else 0 := by
  rw [coeff_plus]
  unfold project
  rw [proj_coeff (hx.sum true),proj_coeff (hy.sum true),range_pos]
  split
  · rw [← coeff_plus,he,coeff_scale,tone_coefficient]
  simp

theorem polarized_modes
    (hx : ∀ t, asReal X t = -(sin t:ℂ)*asReal b t)
    (hy : ∀ t, asReal Y t = (cos t:ℂ)*asReal b t) :
    (X+Complex.I • Y = Complex.I • (tone 1 * b)) ∧
    (X+(-Complex.I) • Y = (-Complex.I) • (tone (-1) * b)) := by
  constructor
  · apply asReal_inj
    funext t
    change asReal X t + Complex.I * asReal Y t = Complex.I * (asReal (tone 1) t * asReal b t)
    rw [hx,hy,tone_pos]
    ring_nf
    simp [Complex.I_sq]

  apply asReal_inj
  funext t
  change asReal X t + (-Complex.I) * asReal Y t = (-Complex.I) * (asReal (tone (-1)) t * asReal b t)
  rw [hx,hy,tone_neg]
  ring_nf
  simp [Complex.I_sq]


theorem combination_projected (hg : Graph X X') (hh : Graph Y Y')
    (hx : ∀ t, asReal X t = -(sin t:ℂ)*asReal b t)
    (hy : ∀ t, asReal Y t = (cos t:ℂ)*asReal b t)
    (hb : ∀ t, asReal b (t+π) = asReal b t) :
    combination (project true X) (project true Y) =
      (Complex.I * fourierCoeff b 0) • tone 0 := by
  obtain ⟨hp,hn⟩ := polarized_modes hx hy
  apply wave_ext
  intro l
  rw [combination,coeff_add,tone_coefficient,tone_coefficient,
    projected_polarization hg hh Complex.I 1 _ hp,
    projected_polarization hg hh (-Complex.I) (-1) _ hn,coeff_scale,tone,
    fourierCoeff_fourier,show l-(-1)-1=l by omega,show l-1-(-1)=l by omega]
  by_cases h : l = 0
  · subst l; norm_num
  by_cases h₁ : l = 1
  · subst l; norm_num [even_zero b hb]
  rcases lt_or_gt_of_ne h with h₂|h₂
  · simp [h,Ne.symm h,show ¬0 ≤ l by omega,show ¬1 < l by omega]
  simp [h,Ne.symm h,show 0 ≤ l by omega,show 1 < l by omega]

theorem first_energy (hg : Graph X X') (hh : Graph Y Y')
    (hx : ∀ t, asReal X t = -(sin t:ℂ)*asReal b t)
    (hy : ∀ t, asReal Y t = (cos t:ℂ)*asReal b t)
    (hb : ∀ t, asReal b (t+π) = asReal b t) (t : ℝ) :
    2*((cos t:ℂ)*asReal (project true X) t+(sin t:ℂ)*asReal (project true Y) t) =
      Complex.I * fourierCoeff b 0 := by
  rw [← combination_value,combination_projected hg hh hx hy hb]
  simp [asReal,tone]

#print axioms coeff_scale
#print axioms coeff_add
#print axioms projected_polarization
#print axioms polarized_modes
#print axioms combination_projected
#print axioms first_energy
end Helmholtz.P1S5Angular
end
