import ClassicalFPP.ProductCompactCartan
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section

open LieAlgebra LieModule
open scoped TensorProduct

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem shift_power_map {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W)
    (a : Module.End ℂ V) (b : Module.End ℂ W) (hf : ∀ x, f (a x) = b (f x))
    (c : ℂ) (n : ℕ) (x : V) :
    f (((a - c • 1) ^ n) x) = ((b - c • 1) ^ n) (f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pow_succ', Module.End.mul_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, hf, ih]

private theorem scalar_shift_kills {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : ℂ) (hc : c ≠ 0) (x : V) (n : ℕ)
    (hn : (((0 : Module.End ℂ V) - c • 1) ^ n) x = 0) : x = 0 := by
  simp only [zero_sub, ← neg_smul, smul_pow, one_pow,
    LinearMap.smul_apply, Module.End.one_apply] at hn
  exact (smul_eq_zero.mp hn).resolve_left (pow_ne_zero n (neg_ne_zero.mpr hc))

private theorem one_factor_joint_iff {L V W : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieRing.IsNilpotent L] [AddCommGroup V] [Module ℂ V]
    [LieRingModule L V] [LieModule ℂ L V] [AddCommGroup W] [Module ℂ W]
    (α : Module.Dual ℂ L) (β : Module.Dual ℂ W) (x : V) :
    (∀ u w, ∃ n : ℕ, ((toEnd ℂ L V u - (α u + β w) • 1) ^ n) x = 0) ↔
      x ∈ genWeightSpace V α ∧ (β ≠ 0 → x = 0) := by
  constructor
  · intro hx
    constructor
    · apply (mem_genWeightSpace V _ _).mpr
      intro u
      simpa only [map_zero, add_zero] using hx u 0
    · intro hβ
      by_contra hx0
      apply hβ
      ext w
      obtain ⟨n, hn⟩ := hx 0 w
      have hp : (((0 : Module.End ℂ V) - β w • 1) ^ n) x = 0 := by
        simpa only [map_zero, zero_add] using hn
      by_contra hw
      exact hx0 (scalar_shift_kills (β w) hw x n hp)
  · rintro ⟨hx, hzero⟩ u w
    by_cases hβ : β = 0
    · simpa only [hβ, LinearMap.zero_apply, add_zero] using
        (mem_genWeightSpace V _ _).mp hx u
    · rw [hzero hβ]
      exact ⟨0, rfl⟩

section RootSpaces

variable {L L₁ L₂ : Type*} [LieRing L] [LieAlgebra ℂ L]
  [LieRing L₁] [LieAlgebra ℂ L₁] [LieRing L₂] [LieAlgebra ℂ L₂]
  (T : LieSubalgebra ℂ L) (H : LieSubalgebra ℂ L₁) (J : LieSubalgebra ℂ L₂)
  [LieRing.IsNilpotent T] [LieRing.IsNilpotent H] [LieRing.IsNilpotent J]
  (E : L ≃ₗ⁅ℂ⁆ (L₁ × L₂)) (F : T ≃ₗ⁅ℂ⁆ (H × J))
  (hE : ∀ z : T, E z.val = ((F z).1.val, (F z).2.val))

include hE in
private theorem rootspace_components (χ : T → ℂ) (x : L) :
    x ∈ rootSpace T χ ↔
      (∀ z : T, ∃ n : ℕ,
        ((toEnd ℂ H L₁ (F z).1 - χ z • 1) ^ n) (E x).1 = 0) ∧
      (∀ z : T, ∃ n : ℕ,
        ((toEnd ℂ J L₂ (F z).2 - χ z • 1) ^ n) (E x).2 = 0) := by
  have hf (z : T) (v : L) : E (toEnd ℂ T L z v) =
      (toEnd ℂ H L₁ (F z).1 (E v).1, toEnd ℂ J L₂ (F z).2 (E v).2) := by
    change E ⁅z.val, v⁆ = _
    rw [E.map_lie, hE z]
    rfl
  have hp₁ (z : T) (n : ℕ) :
      (E (((toEnd ℂ T L z - χ z • 1) ^ n) x)).1 =
        ((toEnd ℂ H L₁ (F z).1 - χ z • 1) ^ n) (E x).1 :=
    shift_power_map ((LinearMap.fst ℂ L₁ L₂).comp E.toLinearEquiv.toLinearMap)
      _ _ (fun v => congrArg Prod.fst (hf z v)) (χ z) n x
  have hp₂ (z : T) (n : ℕ) :
      (E (((toEnd ℂ T L z - χ z • 1) ^ n) x)).2 =
        ((toEnd ℂ J L₂ (F z).2 - χ z • 1) ^ n) (E x).2 :=
    shift_power_map ((LinearMap.snd ℂ L₁ L₂).comp E.toLinearEquiv.toLinearMap)
      _ _ (fun v => congrArg Prod.snd (hf z v)) (χ z) n x
  rw [mem_genWeightSpace]
  constructor
  · intro hx
    constructor
    · intro z
      obtain ⟨n, hn⟩ := hx z
      exact ⟨n, by rw [← hp₁ z n, hn, map_zero]; rfl⟩
    · intro z
      obtain ⟨n, hn⟩ := hx z
      exact ⟨n, by rw [← hp₂ z n, hn, map_zero]; rfl⟩
  · rintro ⟨h₁, h₂⟩ z
    obtain ⟨m, hm⟩ := h₁ z
    obtain ⟨n, hn⟩ := h₂ z
    refine ⟨m + n, ?_⟩
    apply E.injective
    rw [map_zero]
    apply Prod.ext
    · change (E (((toEnd ℂ T L z - χ z • 1) ^ (m + n)) x)).1 = 0
      rw [hp₁, Nat.add_comm m n, pow_add, Module.End.mul_apply, hm, map_zero]
    · change (E (((toEnd ℂ T L z - χ z • 1) ^ (m + n)) x)).2 = 0
      rw [hp₂, pow_add, Module.End.mul_apply, hn, map_zero]

include hE in
theorem rootspace_split_iff (α : Module.Dual ℂ H) (β : Module.Dual ℂ J) (x : L) :
    x ∈ rootSpace T (fun z => α (F z).1 + β (F z).2) ↔
      ((E x).1 ∈ rootSpace H α ∧ (β ≠ 0 → (E x).1 = 0)) ∧
      ((E x).2 ∈ rootSpace J β ∧ (α ≠ 0 → (E x).2 = 0)) := by
  rw [rootspace_components T H J E F hE]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · apply (one_factor_joint_iff α β (E x).1).mp
      intro u v
      simpa only [F.apply_symm_apply] using h₁ (F.symm (u, v))
    · apply (one_factor_joint_iff β α (E x).2).mp
      intro v u
      simpa only [F.apply_symm_apply, add_comm] using h₂ (F.symm (u, v))
  · rintro ⟨h₁, h₂⟩
    have h₁ := (one_factor_joint_iff α β (E x).1).mpr h₁
    have h₂ := (one_factor_joint_iff β α (E x).2).mpr h₂
    constructor
    · intro z
      exact h₁ (F z).1 (F z).2
    · intro z
      simpa only [add_comm] using h₂ (F z).2 (F z).1

include hE in
theorem rootspace_nonzero_iff (α : Module.Dual ℂ H) (β : Module.Dual ℂ J) :
    rootSpace T (fun z => α (F z).1 + β (F z).2) ≠ ⊥ ↔
      (rootSpace H α ≠ ⊥ ∧ β = 0) ∨ (rootSpace J β ≠ ⊥ ∧ α = 0) := by
  classical
  constructor
  · intro hz
    obtain ⟨x, hx, hx0⟩ :=
      (⟨_, hz⟩ : Weight ℂ T L).exists_ne_zero
    obtain ⟨⟨h₁, hv₁⟩, ⟨h₂, hv₂⟩⟩ := (rootspace_split_iff T H J E F hE α β x).mp hx
    by_cases hx₁ : (E x).1 = 0
    · have hx₂ : (E x).2 ≠ 0 := by
        intro hx₂
        apply hx0
        apply E.injective
        rw [map_zero]
        exact Prod.ext hx₁ hx₂
      refine Or.inr ⟨?_, ?_⟩
      · intro h
        exact hx₂ (by simpa only [h, LieSubmodule.mem_bot] using h₂)
      · by_contra hα
        exact hx₂ (hv₂ hα)
    · refine Or.inl ⟨?_, ?_⟩
      · intro h
        exact hx₁ (by simpa only [h, LieSubmodule.mem_bot] using h₁)
      · by_contra hβ
        exact hx₁ (hv₁ hβ)
  · rintro (⟨hα, rfl⟩ | ⟨hβ, rfl⟩)
    · obtain ⟨v, hv, hv0⟩ := (⟨α, hα⟩ : Weight ℂ H L₁).exists_ne_zero
      let x := E.symm (v, 0)
      have hx : x ∈ rootSpace T (fun z => α (F z).1 + (0 : Module.Dual ℂ J) (F z).2) := by
        apply (rootspace_split_iff T H J E F hE α 0 x).mpr
        dsimp only [x]
        rw [E.apply_symm_apply]
        exact ⟨⟨hv, fun h => False.elim (h rfl)⟩, ⟨zero_mem _, fun _ => rfl⟩⟩
      intro hz
      have hx0 : x = 0 := by simpa only [hz, LieSubmodule.mem_bot] using hx
      have he := congrArg (fun y : L => (E y).1) hx0
      simp only [x, E.apply_symm_apply, map_zero, Prod.fst_zero] at he
      exact hv0 he
    · obtain ⟨v, hv, hv0⟩ := (⟨β, hβ⟩ : Weight ℂ J L₂).exists_ne_zero
      let x := E.symm (0, v)
      have hx : x ∈ rootSpace T (fun z => (0 : Module.Dual ℂ H) (F z).1 + β (F z).2) := by
        apply (rootspace_split_iff T H J E F hE 0 β x).mpr
        dsimp only [x]
        rw [E.apply_symm_apply]
        exact ⟨⟨zero_mem _, fun _ => rfl⟩, ⟨hv, fun h => False.elim (h rfl)⟩⟩
      intro hz
      have hx0 : x = 0 := by simpa only [hz, LieSubmodule.mem_bot] using hx
      have he := congrArg (fun y : L => (E y).2) hx0
      simp only [x, E.apply_symm_apply, map_zero, Prod.snd_zero] at he
      exact hv0 he

end RootSpaces

universe u

variable {A₁ A₂ g h : Type u} [CommRing A₁] [HopfAlgebra ℝ A₁]
  [CommRing A₂] [HopfAlgebra ℝ A₂]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [LieAlgebra.IsSemisimple ℝ g]
  [LieRing h] [LieAlgebra ℝ h] [FiniteDimensional ℝ h] [LieAlgebra.IsSemisimple ℝ h]
  (P : CartanPair A₁ g) (Q : CartanPair A₂ h)
  (H : LieSubalgebra ℂ P.k) (J : LieSubalgebra ℂ Q.k)

/-- Factor weights are identified with weights on the original product compact Cartan. -/
def productCompactWeightEquiv :
    (Module.Dual ℂ H × Module.Dual ℂ J) ≃ₗ[ℂ]
      Module.Dual ℂ (productCompactCartan P Q H J) :=
  (Module.dualProdDualEquivDual ℂ H J).trans
    (productCompactCartanEquiv P Q H J).toLinearEquiv.dualMap

theorem productCompactWeightEquiv_apply (α : Module.Dual ℂ H) (β : Module.Dual ℂ J)
    (z : productCompactCartan P Q H J) :
    productCompactWeightEquiv P Q H J (α, β) z =
      α (productCompactCartanEquiv P Q H J z).1 +
        β (productCompactCartanEquiv P Q H J z).2 := rfl

/-- A product compact root space has precisely the permitted factor components;
a nonzero weight on the other factor forces a component to vanish. -/
theorem mem_productCompactRootSpace_iff [H.IsCartanSubalgebra] [J.IsCartanSubalgebra]
    (α : Module.Dual ℂ H) (β : Module.Dual ℂ J) (x : (productCartanPair P Q).k) :
    x ∈ rootSpace (productCompactCartan P Q H J)
      (productCompactWeightEquiv P Q H J (α, β)) ↔
      ((productCompactLieEquiv P Q x).1 ∈ rootSpace H α ∧
        (β ≠ 0 → (productCompactLieEquiv P Q x).1 = 0)) ∧
      ((productCompactLieEquiv P Q x).2 ∈ rootSpace J β ∧
        (α ≠ 0 → (productCompactLieEquiv P Q x).2 = 0)) :=
  rootspace_split_iff _ H J (productCompactLieEquiv P Q)
    (productCompactCartanEquiv P Q H J)
    (fun z => (productCompactCartanEquiv_apply P Q H J z).symm) α β x

/-- A product compact weight has a nonzero root space exactly when it is
supported on a factor with a nonzero root space. The zero weight is retained. -/
theorem productCompactRootSpace_ne_bot_iff [H.IsCartanSubalgebra] [J.IsCartanSubalgebra]
    (α : Module.Dual ℂ H) (β : Module.Dual ℂ J) :
    rootSpace (productCompactCartan P Q H J)
      (productCompactWeightEquiv P Q H J (α, β)) ≠ ⊥ ↔
      (rootSpace H α ≠ ⊥ ∧ β = 0) ∨ (rootSpace J β ≠ ⊥ ∧ α = 0) :=
  rootspace_nonzero_iff _ H J (productCompactLieEquiv P Q)
    (productCompactCartanEquiv P Q H J)
    (fun z => (productCompactCartanEquiv_apply P Q H J z).symm) α β

end ClassicalFPP
