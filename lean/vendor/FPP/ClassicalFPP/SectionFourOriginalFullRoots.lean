import ClassicalFPP.SectionFourOriginalFullCartan

noncomputable section
open Matrix LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped TensorProduct

set_option maxHeartbeats 700000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

variable (r : ℕ)
local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification
local notation "g" => ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ
local notation "𝔱" => originalNativeFullCartan r
local notation "C" => originalNativeSymplecticMatrixCoordinates r
local notation "Idx" => Fin r ⊕ Fin r
local notation "ζ" => originalNativeFullCartanCoordinates r

private theorem full_bracket_entry (H : 𝔱) (X : g) (p q : Idx) :
    ((C).lie ⁅H.val, X⁆).val p q =
      (nativeSignedDiagonal ((ζ) H) p - nativeSignedDiagonal ((ζ) H) q) *
        ((C).lie X).val p q := by
  rw [(C).lie.map_lie]
  change ( (((C).lie H.val).val) * ((C).lie X).val -
    ((C).lie X).val * (((C).lie H.val).val)) p q = _
  rw [originalNativeFullCartan_matrix, Matrix.sub_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

private theorem full_iterate_entry (H : 𝔱) (t : ℂ) (X : g) (p q : Idx) (n : ℕ) :
    ((C).lie (((LieModule.toEnd ℂ 𝔱 g H - t • 1) ^ n) X)).val p q =
      (nativeSignedDiagonal ((ζ) H) p - nativeSignedDiagonal ((ζ) H) q - t) ^ n *
        ((C).lie X).val p q := by
  let T : Module.End ℂ g := LieModule.toEnd ℂ 𝔱 g H - t • 1
  change ((C).lie ((T ^ n) X)).val p q = _
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    change ((C).lie (⁅H.val, (T ^ n) X⁆ - t • (T ^ n) X)).val p q = _
    rw [map_sub, map_smul]
    change ((C).lie ⁅H.val, (T ^ n) X⁆).val p q -
      t * ((C).lie ((T ^ n) X)).val p q = _
    rw [full_bracket_entry, ih, pow_succ']
    ring

/-- The full generalized weight space is determined by the original
matrix entries in the native Cartan coordinates. -/
theorem originalNativeFull_genWeightSpace_iff (χ : 𝔱 → ℂ) (X : g) :
    X ∈ genWeightSpace g χ ↔
      ∀ p q, ((C).lie X).val p q ≠ 0 → ∀ H : 𝔱,
        χ H = nativeSignedDiagonal ((ζ) H) p - nativeSignedDiagonal ((ζ) H) q := by
  constructor
  · intro hX p q hpq H
    obtain ⟨n, hn⟩ := (mem_genWeightSpace g χ X).mp hX H
    have he := congrArg (fun Y : g ↦ ((C).lie Y).val p q) hn
    rw [full_iterate_entry, map_zero] at he
    change (_ ^ n) * ((C).lie X).val p q = 0 at he
    exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he).resolve_right hpq))).symm
  · intro hx
    apply weightSpace_le_genWeightSpace g χ
    apply (mem_weightSpace _ _).mpr
    intro H
    apply (C).lie.injective
    apply Subtype.ext
    ext p q
    change ((C).lie ⁅H.val, X⁆).val p q = ((C).lie (χ H • X)).val p q
    rw [full_bracket_entry, map_smul]
    change (nativeSignedDiagonal ((ζ) H) p - nativeSignedDiagonal ((ζ) H) q) *
      ((C).lie X).val p q = χ H * ((C).lie X).val p q
    by_cases hz : ((C).lie X).val p q = 0
    · rw [hz, mul_zero, mul_zero]
    · rw [hx p q hz H]

/-- Every full root is a difference of two distinct signed original
diagonal coordinates. The ordered pair is not asserted to be unique. -/
theorem originalNativeFull_root_coordinates (α : (𝔱).root) :
    ∃ p q : Idx, p ≠ q ∧ ∀ H : 𝔱,
      α.1 H = nativeSignedDiagonal ((ζ) H) p - nativeSignedDiagonal ((ζ) H) q := by
  let χ : 𝔱 → ℂ := α.1
  have hnb : genWeightSpace g χ ≠ ⊥ := α.1.genWeightSpace_ne_bot
  obtain ⟨X, hX, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show (genWeightSpace g χ).toSubmodule ≠ ⊥ from fun he ↦
      hnb (LieSubmodule.toSubmodule_injective he))
  have hx' : ((C).lie X).val ≠ 0 := by
    intro he
    have hzero : (C).lie X = 0 := Subtype.ext he
    exact hx ((C).lie.injective (hzero.trans (map_zero (C).lie).symm))
  obtain ⟨p, q, hpq⟩ : ∃ p q, ((C).lie X).val p q ≠ 0 := by
    by_contra! he
    exact hx' (Matrix.ext fun p q ↦ he p q)
  have he := (originalNativeFull_genWeightSpace_iff r χ X).mp hX p q hpq
  refine ⟨p, q, ?_, he⟩
  rintro rfl
  apply (𝔱).isNonZero_coe_root α
  exact funext fun H ↦ (he H).trans (sub_self _)

abbrev originalNativeFullCartanParameter (c : Fin r → ℝ) : 𝔱 :=
  ⟨originalNativeParameterElement r c, originalNativeParameterElement_mem_fullCartan r c⟩

theorem originalNativeFull_root_grading_real (α : (𝔱).root) (c : Fin r → ℝ) :
    (α.1 (originalNativeFullCartanParameter r c)).im = 0 := by
  obtain ⟨p, q, _, hpq⟩ := originalNativeFull_root_coordinates r α
  rw [hpq, originalNativeFullCartanCoordinates_parameter]
  cases p <;> cases q <;> simp [nativeSignedDiagonal]

/-- The actual original full positive Cartan for any regular real signed
diagonal choice; it uses the original compact grading elements. -/
def originalNativeFullPositiveCartan (b : Fin r → ℝ)
    (hb : Function.Injective (nativeSignedDiagonal (fun i ↦ (b i : ℂ)))) :
    PositiveCartan g where
  h := originalNativeFullCartan r
  positiveElement := originalNativeFullCartanParameter r b
  regular α := by
    obtain ⟨p, q, hpq, he⟩ := originalNativeFull_root_coordinates r α
    have hn : α.1 (originalNativeFullCartanParameter r b) ≠ 0 := by
      rw [he, originalNativeFullCartanCoordinates_parameter]
      exact sub_ne_zero.mpr (fun hz ↦ hpq (hb hz))
    intro hre
    exact hn (Complex.ext hre (originalNativeFull_root_grading_real r α b))

private theorem standard_signed_diagonal_injective :
    Function.Injective
      (nativeSignedDiagonal (fun i : Fin r ↦ (((r : ℝ) - i.val : ℝ) : ℂ))) := by
  have hp (i : Fin r) : (0 : ℝ) < (r : ℝ) - i.val := by
    exact sub_pos.mpr (by exact_mod_cast i.isLt)
  intro p q he
  have hr := congrArg Complex.re he
  cases p with
  | inl i =>
    cases q with
    | inl j =>
      congr 1
      apply Fin.ext
      change (r : ℝ) - i.val = (r : ℝ) - j.val at hr
      exact_mod_cast (by linarith : (i.val : ℝ) = j.val)
    | inr j =>
      change (r : ℝ) - i.val = -((r : ℝ) - j.val) at hr
      have hi := hp i
      have hj := hp j
      exfalso
      linarith
  | inr i =>
    cases q with
    | inl j =>
      change -((r : ℝ) - i.val) = (r : ℝ) - j.val at hr
      have hi := hp i
      have hj := hp j
      exfalso
      linarith
    | inr j =>
      congr 1
      apply Fin.ext
      change -((r : ℝ) - i.val) = -((r : ℝ) - j.val) at hr
      exact_mod_cast (by linarith : (i.val : ℝ) = j.val)

theorem originalNativeFullPositiveCartan_exists :
    ∃ data : PositiveCartan g, data.h = originalNativeFullCartan r :=
  ⟨originalNativeFullPositiveCartan r (fun i ↦ (r : ℝ) - i.val)
    (standard_signed_diagonal_injective r), rfl⟩

end ClassicalFPP.SectionFour
