import Upq.Aq.RealQuotient

/-! # Integral weights of inflated representations and their submodules -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular CompactWeights WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

variable {V U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]

namespace Fibre
variable {D : Units q h V} {R : Units q h U}

abbrev diagonal (D : Units q h V) := fun i ↦ D i i

theorem standard_weight (p : ℕ) (σ : Perm (Fin q)) (x : AllSlots q h → ℤ)
    (b : Weight h) (v) (hv : v ∈ (residualSpace p x).weight b) :
    WeightVector (standard p σ x) (fill (raw p σ x) b) v := by
  rintro (i|i)
  · simp [standard,inflate,fill,paired]
  exact hv i

theorem standard_character (p : ℕ) (σ : Perm (Fin q)) (x : AllSlots q h → ℤ) :
    IsCharacter (diagonal (standard p σ x)) (fibreCharacter p σ x) :=
  fibre_weights p σ x _ (standard_weight p σ x)

theorem standard_integral (p : ℕ) (σ : Perm (Fin q)) (x : AllSlots q h → ℤ) :
    Integral σ (standard p σ x) := by
  have hr : (residualSpace p x).Rational := (CompactWeights.simple _ _).rational
  refine ⟨?_,?_,hr.bracket⟩
  · intro v
    refine Submodule.span_mono ?_ (hr.integral v)
    rintro w ⟨b,hb⟩
    exact ⟨_,standard_weight p σ x b w hb⟩
  rintro (i|i) (j|j) _ b v hv
  · by_cases he : i = j
    · subst j
      have e : move b (.inl i) (.inl i) = b := by ext; simp [move]
      rw [e,hv]
      intro k
      rw [map_smul,hv,smul_comm]
    intro k
    simp only [standard,inflate,if_neg he,LinearMap.zero_apply,map_zero,smul_zero]
  · intro k; simp [standard,inflate]
  · intro k; simp [standard,inflate]
  have hb : v ∈ (residualSpace p x).weight (fun k ↦ b (rest k)) := fun k ↦ hv (rest k)
  rintro (k|k)
  · simp only [move,reduceCtorEq,if_false,add_zero,sub_zero]
    change _ = (b (.inl k):ℂ) • (residualSpace p x).E i j v
    rw [← map_smul,← hv]
    simp [standard,inflate]
  have ht := ((residualSpace p x).mem_weight _ _).mp (hr.shift i j hb) k
  simpa only [standard,inflate,Pi.sub_apply,Pi.add_apply,Angular.box,rest,move,
    Sum.inr.injEq] using ht

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ U]

theorem ker_character {f : V →ₗ[ℂ] U} (hf : Map σ D R f) (ho : Function.Surjective f)
    {F H : RingOf (AllSlots q h)} (hD : IsCharacter (diagonal D) F)
    (hR : IsCharacter (diagonal R) H) :
    IsCharacter (diagonal (restrict hf.kernel)) (F - H) := by
  intro l
  rw [map_sub,hD l,hR l,sub_eq_iff_eq_add]
  exact exact_trace f.ker.subtype f Subtype.val_injective ho (Submodule.range_subtype _)
    (operators_natural _ _ _ (fun i v ↦ restrict_apply hf.kernel (le_refl _) v) l)
    (operators_natural _ _ _ (fun i ↦ hf i i le_rfl) l)

end Fibre


end Upq.Aq.Pf.Isotropic
end
