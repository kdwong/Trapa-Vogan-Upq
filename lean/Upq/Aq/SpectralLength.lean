import Upq.Aq.FiniteTests
import Upq.Aq.EulerSpectrum
import Upq.Aq.SeriesExact
import ClassicalFPP.ExactCompactMultiplicities

/-! # Finite length at an integral infinitesimal character -/

noncomputable section
open ClassicalFPP CategoryTheory Finset
open scoped Classical TensorProduct
namespace Upq.Aq.Pf
open Representations RationalComodule Multiplicities
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p q : ℕ} {G : UnitaryPair p q} {L : Multiset ℤ}
  {X Y Z : Representations.{0} G.pair}

theorem multiplicity_exact {i : Y ⟶ X} {f : X ⟶ Z} (s : ExactPair i f)
    (h : FiniteTypeMultiplicities X.coaction) (μ : Dominant p q) :
    G.multiplicity X μ = G.multiplicity Y μ + G.multiplicity Z μ := by
  let := X.coaction
  let := Y.coaction
  let := Z.coaction
  let := (G.rep μ).action
  let U := Fin (G.rep μ).dim → ℂ
  let j : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] G.A₀) Y.V X.V :=
    ⟨linearMap i,(morphism_intertwines i).2.symm⟩
  let g : TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] G.A₀) X.V Z.V :=
    ⟨linearMap f,(morphism_intertwines f).2.symm⟩
  have := h _ _ (G.rep μ).simple
  obtain ⟨hi,he,hf⟩ := compactMultiplicity_exact (U := U) G.algebraic.linearReductivity j g
    s.inj (LinearMap.exact_iff.mpr s.exact.symm) s.onto
  let : AddCommGroup (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] G.A₀) U X.V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] G.A₀) U Y.V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup (TauCeti.Comodule.Hom ℂ (ℂ ⊗[ℝ] G.A₀) U Z.V) :=
    Module.addCommMonoidToAddCommGroup ℂ
  have eq := (postcompose (U := U) g).finrank_range_add_finrank_ker
  rw [LinearMap.exact_iff.mp he,LinearMap.range_eq_top.mpr hf,finrank_top,
    LinearMap.finrank_range_of_inj hi,add_comm] at eq
  exact eq.symm

theorem spectrum_quotient (f : X ⟶ Z) (hf : Function.Surjective (linearMap f))
    (h : Spectrum G X L) : Spectrum G Z L := by
  obtain ⟨b,hb,hc⟩ := h
  exact ⟨b,hb,Central.row_iff.mpr ((Central.row_iff.mp hc).of_surjective
    (linearMap f) hf (Invariant.map_rho f))⟩

theorem finite_subobject (i : Y ⟶ X) (hi : Function.Injective (linearMap i))
    (h : FiniteTypeMultiplicities X.coaction) : FiniteTypeMultiplicities Y.coaction :=
  admissible_of_subquotient G.algebraic.linearReductivity
    ⟨Y,i,𝟙 _,hi,Function.surjective_id⟩ h

theorem finite_quotient (f : X ⟶ Z) (hf : Function.Surjective (linearMap f))
    (h : FiniteTypeMultiplicities X.coaction) : FiniteTypeMultiplicities Z.coaction :=
  admissible_of_subquotient G.algebraic.linearReductivity
    ⟨X,𝟙 _,f,Function.injective_id,hf⟩ h

/-- One compact test is lost whenever a simple constituent is removed.
Finite multiplicities therefore bound the length. -/
theorem spectral_length (h : FiniteTypeMultiplicities X.coaction) (hs : Spectrum G X L) :
    (∃ A, Series G X A) ∧ (Nontrivial X.V → ∃ μ, G.Occurs X μ) := by
  obtain ⟨S,hS⟩ := finite_tests p q L
  let size := fun Y : Representations.{0} G.pair ↦ ∑ μ ∈ S, G.multiplicity Y μ
  have sum {U V W : Representations.{0} G.pair} {i : U ⟶ V} {f : V ⟶ W}
      (s : ExactPair i f) (hv : FiniteTypeMultiplicities V.coaction) :
      size V = size U + size W := by
    simp only [size,multiplicity_exact s hv,sum_add_distrib]
  suffices ∀ n, ∀ Y : Representations.{0} G.pair, size Y = n → FiniteTypeMultiplicities Y.coaction →
      Spectrum G Y L → (∃ A, Series G Y A) ∧ (Nontrivial Y.V → ∃ μ, G.Occurs Y μ) by
    exact this _ X rfl h hs
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Y hY hM hL
    rcases subsingleton_or_nontrivial Y.V with ht|ht
    · exact ⟨⟨_,.nil ht⟩,fun hn ↦ (not_nontrivial Y.V hn).elim⟩
    obtain ⟨v,hv⟩ := exists_ne (0:Y.V)
    obtain ⟨T,i,hc,hi,w,hw⟩ := generated hM v
    have ht : Nontrivial T.V := ⟨w,0,fun e ↦ hv (hw.symm.trans (by rw [e,map_zero]))⟩
    obtain ⟨Q⟩ := G.simpleQuotient_of_nontrivial T hc ht
    have hT := restrict_spectrum i hi hL
    obtain ⟨μ,hμ,ho⟩ := hS Q.hc Q.simple (spectrum_quotient Q.projection Q.onto hT)
    have hp : 0 < size Q.Y := lt_of_lt_of_le ((G.occurs_iff_positive _ Q.hc _).mp ho)
      (single_le_sum (f := G.multiplicity Q.Y) (fun _ _ ↦ Nat.zero_le _) hμ)
    have s := ExactPair.kernel Q.projection Q.onto
    have t : ExactPair i (cokernelProjection i) :=
      ⟨hi,cokernelProjection_surjective i,(ker_cokernelProjection i).symm⟩
    have h₁ := sum t hM
    have h₂ := sum s (T.admissible hc)
    obtain ⟨⟨_,hK⟩,_⟩ := ih _ (show _ < n from by rw [← hY,h₁,h₂]; omega) _ rfl
      (finite_subobject _ s.inj (T.admissible hc)) (restrict_spectrum _ s.inj hT)
    obtain ⟨⟨_,hC⟩,_⟩ := ih _ (show _ < n from by rw [← hY,h₁,h₂]; omega) _ rfl
      (finite_quotient _ t.onto hM) (spectrum_quotient _ t.onto hL)
    refine ⟨⟨_,t.add (.cons ⟨Q.Y,Q.hc,Q.simple⟩ _ _ s.inj s.onto s.exact hK) hC⟩,fun _ ↦ ⟨μ,?_⟩⟩
    let := hM _ _ (G.rep μ).simple
    apply ((G.rep μ).occurs_iff_finrank_pos Y.coaction).mpr
    change 0 < G.multiplicity Y μ
    rw [multiplicity_exact t hM,multiplicity_exact s (T.admissible hc)]
    have := (G.occurs_iff_positive _ Q.hc _).mp ho
    omega

end Upq.Aq.Pf
end
