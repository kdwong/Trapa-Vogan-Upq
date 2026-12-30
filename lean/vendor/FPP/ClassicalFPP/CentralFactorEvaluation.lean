import ClassicalFPP.EnvelopingCharacterTranslation
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.Prod

noncomputable section

open LieAlgebra UniversalEnvelopingAlgebra

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A S : Type*} [LieRing A] [LieAlgebra ℂ A]
  [LieRing S] [LieAlgebra ℂ S]

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "Z" => Subalgebra.center ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ

/-- The two enveloping algebras commute under their inclusions into
the enveloping algebra of the product Lie algebra. -/
theorem envelopingProductFactors_commute (u : U A) (v : U S) :
    Commute (Umap (LieHom.inl ℂ A S) u) (Umap (LieHom.inr ℂ A S) v) := by
  let i := Umap (LieHom.inl ℂ A S)
  let j := Umap (LieHom.inr ℂ A S)
  have hletter (x : A) : Commute (ι ℂ ((x, 0) : A × S)) (j v) := by
    induction v using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
    | «ι» y =>
      rw [show j (ι ℂ y) = ι ℂ ((0, y) : A × S) from
        TauCeti.UniversalEnvelopingAlgebra.map_ι ℂ (LieHom.inr ℂ A S) y]
      have hb : ⁅((x, 0) : A × S), ((0, y) : A × S)⁆ = 0 := by ext <;> simp
      have he := congrArg (ι ℂ) hb
      rw [LieHom.map_lie, map_zero] at he
      exact sub_eq_zero.mp he
    | algebraMap c =>
      rw [AlgHom.commutes]
      exact (Algebra.commutes c _).symm
    | add a b ha hb => rw [map_add]; exact ha.add_right hb
    | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
  change Commute (i u) (j v)
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | «ι» x =>
    rw [show i (ι ℂ x) = ι ℂ ((x, 0) : A × S) from
      TauCeti.UniversalEnvelopingAlgebra.map_ι ℂ (LieHom.inl ℂ A S) x]
    exact hletter x
  | algebraMap c =>
    rw [AlgHom.commutes]
    exact Algebra.commutes c _
  | add a b ha hb => rw [map_add]; exact ha.add_left hb
  | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb

variable [IsLieAbelian A]

private def centralFactorCharacter (η : Module.Dual ℂ A) : A × S →ₗ⁅ℂ⁆ ℂ where
  toLinearMap := η.comp (LieHom.fst ℂ A S).toLinearMap
  map_lie' := by
    intro x y
    change η ⁅x.1, y.1⁆ = ⁅η x.1, η y.1⁆
    rw [LieModule.IsTrivial.trivial, map_zero, Ring.lie_def, mul_comm, sub_self]

/-- Specialization of the abelian factor of a product Lie algebra to a scalar character. -/
def specializeCentralFactor (η : Module.Dual ℂ A) : U (A × S) →ₐ[ℂ] U S :=
  (Umap (LieHom.snd ℂ A S)).comp (characterTranslation (centralFactorCharacter η) 1)

@[simp] theorem specializeCentralFactor_ι (η : Module.Dual ℂ A) (x : A × S) :
    specializeCentralFactor η (ι ℂ x) = ι ℂ x.2 + algebraMap ℂ (U S) (η x.1) := by
  simp only [specializeCentralFactor, AlgHom.comp_apply, characterTranslation_ι, one_mul,
    map_add, TauCeti.UniversalEnvelopingAlgebra.map_ι, LieHom.snd_apply, AlgHom.commutes]
  rfl

theorem specializeCentralFactor_comp_inr (η : Module.Dual ℂ A) :
    (specializeCentralFactor η).comp (Umap (LieHom.inr ℂ A S)) = AlgHom.id ℂ (U S) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  change specializeCentralFactor η (Umap (LieHom.inr ℂ A S) (ι ℂ x)) = ι ℂ x
  simp only [TauCeti.UniversalEnvelopingAlgebra.map_ι, LieHom.inr_apply,
    specializeCentralFactor_ι, map_zero, add_zero]

/-- Specialization maps the enveloping center into the center of the second factor. -/
def specializeCentralFactorOnCenter (η : Module.Dual ℂ A) :
    Z (U (A × S)) →ₐ[ℂ] Z (U S) := by
  let E := specializeCentralFactor (S := S) η
  refine (E.comp (Z (U (A × S))).val).codRestrict (Z (U S)) fun z ↦ ?_
  apply Subalgebra.mem_center_iff.mpr
  intro y
  have hy : E (Umap (LieHom.inr ℂ A S) y) = y :=
    DFunLike.congr_fun (specializeCentralFactor_comp_inr (S := S) η) y
  change y * E z.val = E z.val * y
  rw [← hy, ← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp z.property _]

/-- The center of the second factor embeds in the enveloping center of the product. -/
def includeSecondFactorOnCenter : Z (U S) →ₐ[ℂ] Z (U (A × S)) := by
  let j := Umap (LieHom.inr ℂ A S)
  have hj (y : S) : j (ι ℂ y) = ι ℂ ((0 : A), y) :=
    TauCeti.UniversalEnvelopingAlgebra.map_ι ℂ (LieHom.inr ℂ A S) y
  have hc (x : A) (u : U S) : Commute (ι ℂ ((x, 0) : A × S)) (j u) := by
    have h := envelopingProductFactors_commute (ι ℂ x) u
    rw [TauCeti.UniversalEnvelopingAlgebra.map_ι] at h
    exact h
  refine (j.comp (Z (U S)).val).codRestrict (Z (U (A × S))) fun z ↦ ?_
  apply Subalgebra.mem_center_iff.mpr
  intro u
  change Commute u (j z.val)
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | «ι» p =>
      obtain ⟨x, y⟩ := p
      have hp : ((x, y) : A × S) = (x, 0) + (0, y) := by ext <;> simp
      have hz : Commute (ι ℂ y) z.val := Subalgebra.mem_center_iff.mp z.property _
      rw [hp, map_add, ← hj]
      exact (hc x z.val).add_left (hz.map j)
  | algebraMap c => exact Algebra.commutes c _
  | add u v hu hv => exact hu.add_left hv
  | mul u v hu hv => exact hu.mul_left hv

@[simp] theorem specializeCentralFactorOnCenter_includeSecondFactorOnCenter
    (η : Module.Dual ℂ A) (z : Z (U S)) :
    specializeCentralFactorOnCenter η (includeSecondFactorOnCenter z) = z :=
  Subtype.ext (DFunLike.congr_fun (specializeCentralFactor_comp_inr η) z.val)

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- On a module where the abelian factor acts by scalars, specialization
leaves the enveloping action of the second factor. -/
theorem lift_eq_comp_specializeCentralFactor (d : A × S →ₗ⁅ℂ⁆ Module.End ℂ V)
    (η : Module.Dual ℂ A) (hη : ∀ (x : A) (v : V), d (x, 0) v = η x • v) :
    lift ℂ d =
      (lift ℂ (d.comp (LieHom.inr ℂ A S))).comp (specializeCentralFactor η) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro x
  ext v
  change lift ℂ d (ι ℂ x) v =
    lift ℂ (d.comp (LieHom.inr ℂ A S)) (specializeCentralFactor η (ι ℂ x)) v
  simp only [specializeCentralFactor_ι, lift_ι_apply, map_add, LieHom.comp_apply,
    LieHom.inr_apply, LinearMap.add_apply]
  rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply]
  have hx : x = (0, x.2) + (x.1, 0) := by ext <;> simp
  conv_lhs => rw [hx, map_add, LinearMap.add_apply, hη]

end ClassicalFPP
