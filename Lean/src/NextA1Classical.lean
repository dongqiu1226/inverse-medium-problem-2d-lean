import NextA1Diagonal
import NextA3Adjoint

/-!
Static inputs referred to in §4.2. This is the conversion from
the ordinary reference formulas to the five rules used by the
subsequent propagation proof.
-/
noncomputable section
namespace Helmholtz.StaticConstruction

structure StaticFacts : Prop where
  symbolic : ∃ Q : Standard.Quantizer, Standard.Algebra Q
  spectralProducts : Standard.SpectralProducts
  calderon : Calderon
  garding : Sharp

theorem StaticFacts.reference (F : StaticFacts) : ReferenceRules := by
  obtain ⟨Q,hq⟩ := F.symbolic
  exact ⟨hq.words,adjoints,F.spectralProducts.symbols,F.calderon,F.garding⟩

end Helmholtz.StaticConstruction
end
