import ClassicalFPP.ProductCompactLieAlgebra
import Mathlib.Algebra.Lie.Engel

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

section Cartans

variable {g h : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]

def productSubalgebra (H : LieSubalgebra ℂ g) (J : LieSubalgebra ℂ h) :
    LieSubalgebra ℂ (g × h) where
  toSubmodule := H.toSubmodule.prod J.toSubmodule
  lie_mem' hx hy := ⟨H.lie_mem hx.1 hy.1, J.lie_mem hx.2 hy.2⟩

def productSubalgebraEquiv (H : LieSubalgebra ℂ g) (J : LieSubalgebra ℂ h) :
    productSubalgebra H J ≃ₗ⁅ℂ⁆ (H × J) where
  toFun x := (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
  invFun x := ⟨(x.1.val, x.2.val), ⟨x.1.property, x.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

private theorem nilpotent_prodMap (a : Module.End ℂ g) (b : Module.End ℂ h)
    (ha : IsNilpotent a) (hb : IsNilpotent b) : IsNilpotent (a.prodMap b) := by
  have hp (n : ℕ) : (a.prodMap b) ^ n = (a ^ n).prodMap (b ^ n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, ih, pow_succ, pow_succ]; rfl
  obtain ⟨m, hm⟩ := ha
  obtain ⟨n, hn⟩ := hb
  refine ⟨m + n, ?_⟩
  rw [hp, pow_add, hm, zero_mul, pow_add, hn, mul_zero]
  rfl

private theorem nilpotent_lie_product [FiniteDimensional ℂ g] [FiniteDimensional ℂ h]
    [LieRing.IsNilpotent g] [LieRing.IsNilpotent h] : LieRing.IsNilpotent (g × h) := by
  apply (LieAlgebra.isNilpotent_iff_forall (R := ℂ)).mpr
  intro x
  change IsNilpotent ((LieAlgebra.ad ℂ g x.1).prodMap (LieAlgebra.ad ℂ h x.2))
  exact nilpotent_prodMap _ _
    ((LieAlgebra.isNilpotent_iff_forall (R := ℂ)).mp inferInstance x.1)
    ((LieAlgebra.isNilpotent_iff_forall (R := ℂ)).mp inferInstance x.2)

theorem productSubalgebra_isCartan [FiniteDimensional ℂ g] [FiniteDimensional ℂ h]
    (H : LieSubalgebra ℂ g) (J : LieSubalgebra ℂ h)
    [H.IsCartanSubalgebra] [J.IsCartanSubalgebra] :
    (productSubalgebra H J).IsCartanSubalgebra := by
  refine ⟨?_, ?_⟩
  · let _ := nilpotent_lie_product (g := H) (h := J)
    exact (productSubalgebraEquiv H J).injective.lieAlgebra_isNilpotent (R := ℂ)
  · ext x
    constructor
    · intro hx
      have hx := (LieSubalgebra.mem_normalizer_iff _ _).mp hx
      have h₁ : x.1 ∈ H.normalizer := (H.mem_normalizer_iff _).mpr fun y hy =>
        (hx (y, 0) ⟨hy, J.zero_mem⟩).1
      have h₂ : x.2 ∈ J.normalizer := (J.mem_normalizer_iff _).mpr fun y hy =>
        (hx (0, y) ⟨H.zero_mem, hy⟩).2
      rw [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at h₁ h₂
      exact ⟨h₁, h₂⟩
    · intro hx
      exact (productSubalgebra H J).le_normalizer hx

def cartanComapEquiv (E : g ≃ₗ⁅ℂ⁆ h) (H : LieSubalgebra ℂ h) :
    H.comap E.toLieHom ≃ₗ⁅ℂ⁆ H := by
  apply E.ofSubalgebras _ H
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    refine ⟨E.symm x, ?_, E.apply_symm_apply x⟩
    change E (E.symm x) ∈ H
    simpa only [E.apply_symm_apply] using hx

theorem cartan_comap_isCartan (E : g ≃ₗ⁅ℂ⁆ h) (H : LieSubalgebra ℂ h)
    [H.IsCartanSubalgebra] : (H.comap E.toLieHom).IsCartanSubalgebra := by
  refine ⟨(cartanComapEquiv E H).injective.lieAlgebra_isNilpotent (R := ℂ), ?_⟩
  ext x
  constructor
  · intro hx
    change E x ∈ H
    rw [← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := H)]
    apply (H.mem_normalizer_iff _).mpr
    intro y hy
    have hp : E.symm y ∈ H.comap E.toLieHom := by
      change E (E.symm y) ∈ H
      simpa only [E.apply_symm_apply] using hy
    have he := (LieSubalgebra.mem_normalizer_iff _ _).mp hx (E.symm y) hp
    change E ⁅x, E.symm y⁆ ∈ H at he
    simpa only [E.map_lie, E.apply_symm_apply] using he
  · intro hx
    exact (H.comap E.toLieHom).le_normalizer hx

end Cartans

universe u

variable {A₁ A₂ g h : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]
  (P : CartanPair A₁ g) (Q : CartanPair A₂ h)
  (H : LieSubalgebra ℂ P.k) (J : LieSubalgebra ℂ Q.k)

/-- The compact Cartan on the original real product, obtained from the two
specified compact Cartans. -/
def productCompactCartan : LieSubalgebra ℂ (productCartanPair P Q).k :=
  (productSubalgebra H J).comap (productCompactLieEquiv P Q).toLieHom

instance productCompactCartanIsCartan [H.IsCartanSubalgebra] [J.IsCartanSubalgebra] :
    (productCompactCartan P Q H J).IsCartanSubalgebra := by
  let _ := productSubalgebra_isCartan H J
  exact cartan_comap_isCartan (productCompactLieEquiv P Q) (productSubalgebra H J)

/-- The original product compact Cartan is Lie equivalent to the product
of the specified factor Cartans. -/
def productCompactCartanEquiv : productCompactCartan P Q H J ≃ₗ⁅ℂ⁆ (H × J) :=
  (cartanComapEquiv (productCompactLieEquiv P Q) (productSubalgebra H J)).trans
    (productSubalgebraEquiv H J)

theorem productCompactCartanEquiv_apply (x : productCompactCartan P Q H J) :
    ((productCompactCartanEquiv P Q H J x).1.val,
      (productCompactCartanEquiv P Q H J x).2.val) = productCompactLieEquiv P Q x.val := rfl

end ClassicalFPP
