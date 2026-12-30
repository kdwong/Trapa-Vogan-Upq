import ClassicalFPP.SectionTenRegularForm
import ClassicalFPP.SectionTenInvariantFunctional

/-! Linear reductivity of a closed subgroup stable under compact conjugation. -/
noncomputable section
open WithConv
open scoped TensorProduct ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace ClassicalFPP.SectionTen
open RationalComodule ABPTV
variable {A B : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  (hA : AlgebraicPointsSeparate A) (hB : AlgebraicPointsSeparate B)
  (γ : CoordinateConjugation A) (δ : CoordinateConjugation B)
  (r : A →ₐc[ℂ] B) (hr : ∀ x, δ.equiv (r x) = r (γ.equiv x))
  (y : Module.Dual ℂ A) (hy : ∀ p : Points A, ∀ x, y (leftTranslate p x) = y x)

local notation "θ" => pointPullback r (F := ℂ)


private theorem finite_components (t : A ⊗[ℂ] A) :
    ∃ D : Submodule ℂ A, FiniteDimensional ℂ D ∧
      ∀ p : Points A, LinearMap.tensorComponent p.ofConv.toLinearMap t ∈ D := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨⊥,inferInstance,fun p ↦ by rw [map_zero]; exact Submodule.zero_mem _⟩
  | tmul x z =>
    refine ⟨Submodule.span ℂ ({x} : Set A),inferInstance,fun p ↦ ?_⟩
    rw [LinearMap.tensorComponent_tmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  | add s t hs ht =>
    obtain ⟨U,hU,hu⟩ := hs
    obtain ⟨V,hV,hv⟩ := ht
    refine ⟨U ⊔ V,inferInstance,fun p ↦ ?_⟩
    rw [map_add]
    exact Submodule.add_mem_sup (hu p) (hv p)

local notation "T" => fun p : Points B ↦ leftTranslate ((θ) p)

/-- All translates of a regular function span a finite-dimensional space. -/
theorem finite_orbit (a : A) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun p ↦ (T) p a)) := by
  obtain ⟨D,hD,hd⟩ := finite_components (TensorProduct.comm ℂ A A (Coalgebra.comul a))
  apply Submodule.finiteDimensional_of_le (S₂ := D)
  apply Submodule.span_le.mpr
  rintro _ ⟨p,rfl⟩
  exact hd ((θ) p)

include hA hB hr hy in
/-- A lift of the constant function one on the subgroup is detected
by a subgroup-invariant functional on the ambient coordinate ring. -/
theorem functional_on_lift (hpos : ∀ x, regularForm γ y x x = 0 → x = 0)
    (a : A) (ha : r a = 1) :
    ∃ g : Module.Dual ℂ A, g a = 1 ∧ ∀ p : Points B, ∀ x, g ((T) p x) = g x := by
  let D := Submodule.span ℂ (Set.range fun p ↦ (T) p a)
  letI : FiniteDimensional ℂ D := finite_orbit r a
  have hd (p : Points B) : (T) p a ∈ D := Submodule.subset_span ⟨p,rfl⟩
  have ht (p q : Points B) (x : A) : (T) p ((T) q x) = (T) (q * p) x := by
    change leftTranslate ((θ) p) (leftTranslate ((θ) q) x) = leftTranslate ((θ) (q * p)) x
    rw [translate_twice hA,map_mul]
  have haD : a ∈ D := by
    have h : leftTranslate ((θ) 1) a ∈ D := hd 1
    rwa [map_one,translate_one hA] at h
  have hD (p : Points B) (x : A) (hx : x ∈ D) : (T) p x ∈ D := by
    refine Submodule.span_induction (p := fun z _ ↦ (T) p z ∈ D) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨q,rfl⟩
      rw [ht]
      exact hd _
    · rw [map_zero]; exact D.zero_mem
    · intro u v _ _ hu hv; rw [map_add]; exact D.add_mem hu hv
    · intro c u _ hu; rw [map_smul]; exact D.smul_mem _ hu
  let f := (1 : Points B).ofConv.toLinearMap.comp r.toAlgHom.toLinearMap
  have hf (p : Points B) : f ((T) p a) = 1 := by
    change (1 : Points B).ofConv (r (leftTranslate ((θ) p) a)) = 1
    rw [restriction_translate hB,leftTranslate_eval,ha,map_one]
  have hi (p : Points B) (x : A) (hx : x ∈ D) : f ((T) p x) = f x := by
    refine Submodule.span_induction (p := fun z _ ↦ f ((T) p z) = f z) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨q,rfl⟩
      rw [ht,hf,hf]
    · rw [map_zero]
    · intro u v _ _ hu hv; rw [map_add,map_add,hu,hv,map_add]
    · intro c u _ hu; rw [map_smul,map_smul,hu,map_smul]
  obtain ⟨g,hg,hi'⟩ := extend_invariant_functional (regularForm γ y) hpos (T)
    (fun p ↦ ⟨δ.point p⁻¹,restricted_adjoint hA γ δ r hr y hy p⟩) D hD f hi
  refine ⟨g,?_,hi'⟩
  rw [hg a haD]
  change (1 : Points B).ofConv (r a) = 1
  rw [ha,map_one]

include hA hB hr hy in
/-- Closed subgroups stable under the conjugation of a compact real
form are linearly reductive. No connectedness assumption is used. -/
theorem reductive_quotient (hs : Function.Surjective r)
    (hpos : ∀ x, regularForm γ y x x = 0 → x = 0) : IsLinearlyReductive.{0} B := by
  apply (reductive_iff_integral hB).mpr
  exact invariant_functional_on_quotient (T) leftTranslate r.toAlgHom.toLinearMap hs
    (restriction_translate hB r) 1 (functional_on_lift hA hB γ δ r hr y hy hpos)

end ClassicalFPP.SectionTen
