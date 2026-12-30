import ClassicalFPP.SectionFourOriginalFullRho

noncomputable section
open Matrix LieAlgebra Langlands.RealCoveringGroups
open scoped TensorProduct Classical

set_option maxHeartbeats 700000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

namespace ClassicalFPP.SectionFour

def signedCoordinateChange {n : ℕ} (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) where
  toFun v i := if ε i then v (σ i) else -v (σ i)
  invFun v j := if ε (σ.symm j) then v (σ.symm j) else -v (σ.symm j)
  left_inv v := by
    funext j
    cases he : ε (σ.symm j) <;> simp [he]
  right_inv v := by
    funext i
    cases he : ε i <;> simp [he]
  map_add' v w := by
    funext i
    cases he : ε i <;> simp [he, add_comm]
  map_smul' z v := by
    funext i
    cases he : ε i <;> simp [he]

def signedRealCoordinateChange {n : ℕ} (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool)
    (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  if ε i then v (σ i) else -v (σ i)

def signedAxisEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    (Fin n ⊕ Fin n) ≃ (Fin n ⊕ Fin n) where
  toFun
    | .inl i => if ε i then .inl (σ i) else .inr (σ i)
    | .inr i => if ε i then .inr (σ i) else .inl (σ i)
  invFun
    | .inl j => if ε (σ.symm j) then .inl (σ.symm j) else .inr (σ.symm j)
    | .inr j => if ε (σ.symm j) then .inr (σ.symm j) else .inl (σ.symm j)
  left_inv p := by
    cases p with
    | inl i => cases he : ε i <;> simp [he]
    | inr i => cases he : ε i <;> simp [he]
  right_inv p := by
    cases p with
    | inl j => cases he : ε (σ.symm j) <;> simp [he]
    | inr j => cases he : ε (σ.symm j) <;> simp [he]

theorem signedCoordinateChange_signedDiagonal {n : ℕ} (σ : Equiv.Perm (Fin n))
    (ε : Fin n → Bool) (v : Fin n → ℂ) (p : Fin n ⊕ Fin n) :
    nativeSignedDiagonal (signedCoordinateChange σ ε v) p =
      nativeSignedDiagonal v (signedAxisEquiv σ ε p) := by
  cases p with
  | inl i => cases he : ε i <;>
      simp [nativeSignedDiagonal, signedCoordinateChange, signedAxisEquiv, he]
  | inr i => cases he : ε i <;>
      simp [nativeSignedDiagonal, signedCoordinateChange, signedAxisEquiv, he]

variable (n : ℕ)
private local instance : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_sp
private local instance : IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) :=
  Langlands.RealCoveringGroups.isKilling_complexification
local notation "𝔱" => originalNativeFullCartan n
local notation "W" => Module.Dual ℂ 𝔱
local notation "Idx" => Fin n ⊕ Fin n
local notation "ζ" => originalNativeFullCartanCoordinates n

/-- A signed coordinate change on the actual original full Cartan. -/
def originalSignedCartanEquiv (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) : 𝔱 ≃ₗ[ℂ] 𝔱 :=
  (ζ).trans ((signedCoordinateChange σ ε).trans (ζ).symm)

def originalSignedWeightEquiv (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) : W ≃ₗ[ℂ] W :=
  (originalSignedCartanEquiv n σ ε).dualMap

theorem originalSignedCartanEquiv_coordinates (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool)
    (H : 𝔱) :
    (ζ) (originalSignedCartanEquiv n σ ε H) = signedCoordinateChange σ ε ((ζ) H) := by
  simp [originalSignedCartanEquiv]

theorem originalSignedCartanEquiv_parameter (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool)
    (b : Fin n → ℝ) :
    originalSignedCartanEquiv n σ ε (originalNativeFullCartanParameter n b) =
      originalNativeFullCartanParameter n (signedRealCoordinateChange σ ε b) := by
  apply (ζ).injective
  rw [originalSignedCartanEquiv_coordinates, originalNativeFullCartanCoordinates_parameter,
    originalNativeFullCartanCoordinates_parameter]
  funext i
  cases he : ε i <;> simp [signedCoordinateChange, signedRealCoordinateChange, he]

theorem originalSignedWeightEquiv_root (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool)
    (p q : Idx) :
    originalSignedWeightEquiv n σ ε (originalFullRootFunctional n p q) =
      originalFullRootFunctional n (signedAxisEquiv σ ε p) (signedAxisEquiv σ ε q) := by
  ext H
  change nativeSignedDiagonal ((ζ) (originalSignedCartanEquiv n σ ε H)) p -
    nativeSignedDiagonal ((ζ) (originalSignedCartanEquiv n σ ε H)) q = _
  rw [originalSignedCartanEquiv_coordinates, signedCoordinateChange_signedDiagonal,
    signedCoordinateChange_signedDiagonal]
  rfl

/-- The signed Cartan change permutes the complete distinct original
root set. -/
theorem originalSignedWeightEquiv_rootSet (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    (originalFullRootSet n).image (originalSignedWeightEquiv n σ ε) = originalFullRootSet n := by
  classical
  let π := signedAxisEquiv σ ε
  ext χ
  constructor
  · rintro hχ
    obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hχ
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hψ
    rw [originalSignedWeightEquiv_root]
    apply Finset.mem_image.mpr
    refine ⟨(π p, π q), Finset.mem_offDiag.mpr
      ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩, rfl⟩
    exact fun he ↦ (Finset.mem_offDiag.mp hpq).2.2 (π.injective he)
  · intro hχ
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hχ
    have hpq' : π.symm p ≠ π.symm q :=
      fun he ↦ (Finset.mem_offDiag.mp hpq).2.2 (π.symm.injective he)
    apply Finset.mem_image.mpr
    refine ⟨originalFullRootFunctional n (π.symm p) (π.symm q), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨(π.symm p, π.symm q), Finset.mem_offDiag.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _, hpq'⟩, rfl⟩
    · rw [originalSignedWeightEquiv_root]
      change originalFullRootFunctional n (π (π.symm p)) (π (π.symm q)) = _
      rw [π.apply_symm_apply, π.apply_symm_apply]

private theorem positive_rootSet_image (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool)
    (b : Fin n → ℝ) :
    ((originalFullRootSet n).filter (fun χ ↦
      0 < (χ (originalNativeFullCartanParameter n (signedRealCoordinateChange σ ε b))).re)).image
        (originalSignedWeightEquiv n σ ε) =
    (originalFullRootSet n).filter (fun χ ↦
      0 < (χ (originalNativeFullCartanParameter n b)).re) := by
  classical
  let F := originalSignedWeightEquiv n σ ε
  have hv (χ : W) :
      F χ (originalNativeFullCartanParameter n b) =
        χ (originalNativeFullCartanParameter n (signedRealCoordinateChange σ ε b)) := by
    change χ (originalSignedCartanEquiv n σ ε (originalNativeFullCartanParameter n b)) = _
    rw [originalSignedCartanEquiv_parameter]
  have hset := originalSignedWeightEquiv_rootSet n σ ε
  ext χ
  constructor
  · intro h
    obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hpset, hψpos⟩ := Finset.mem_filter.mp hψ
    apply Finset.mem_filter.mpr
    refine ⟨?_, ?_⟩
    · rw [← hset]
      exact Finset.mem_image.mpr ⟨ψ, hpset, rfl⟩
    · exact (hv ψ) ▸ hψpos
  · intro h
    obtain ⟨hcset, hχpos⟩ := Finset.mem_filter.mp h
    rw [← hset] at hcset
    obtain ⟨ψ, hψ, hψχ⟩ := Finset.mem_image.mp hcset
    refine Finset.mem_image.mpr ⟨ψ, Finset.mem_filter.mpr ⟨hψ, ?_⟩, hψχ⟩
    have hp : 0 < (F ψ (originalNativeFullCartanParameter n b)).re := by
      simpa only [F, hψχ] using hχpos
    exact (hv ψ) ▸ hp

theorem originalNativeFullRho_rootSet (b : Fin n → ℝ) :
    originalNativeFullRho n b =
      (1 / 2 : ℂ) • ∑ χ ∈ (originalFullRootSet n).filter
        (fun χ ↦ 0 < (χ (originalNativeFullCartanParameter n b)).re), χ := by
  classical
  exact congrArg (fun χ : W ↦ (1 / 2 : ℂ) • χ)
    (originalNativeFull_root_sum n (originalNativeFullCartanParameter n b))

/-- The actual full half-sum transforms under the signed Cartan
equivalence with no condition on the chosen real grading. -/
theorem originalNativeFullRho_signed_transport (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool)
    (b : Fin n → ℝ) :
    originalNativeFullRho n b =
      originalSignedWeightEquiv n σ ε
        (originalNativeFullRho n (signedRealCoordinateChange σ ε b)) := by
  classical
  let F : W ≃ₗ[ℂ] W := originalSignedWeightEquiv n σ ε
  have hs :
      (∑ χ ∈ (originalFullRootSet n).filter
        (fun χ ↦ 0 < (χ (originalNativeFullCartanParameter n b)).re), χ) =
      F (∑ χ ∈ (originalFullRootSet n).filter (fun χ ↦
        0 < (χ (originalNativeFullCartanParameter n (signedRealCoordinateChange σ ε b))).re), χ) := by
    rw [map_sum, ← positive_rootSet_image n σ ε b]
    exact Finset.sum_image F.injective.injOn
  rw [originalNativeFullRho_rootSet, originalNativeFullRho_rootSet]
  change (1 / 2 : ℂ) • _ = F ((1 / 2 : ℂ) • _)
  rw [map_smul, hs]

theorem originalSignedWeightEquiv_coordinate (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool)
    (i : Fin n) :
    originalSignedWeightEquiv n σ ε (originalFullCoordinate n i) =
      if ε i then originalFullCoordinate n (σ i) else -originalFullCoordinate n (σ i) := by
  ext H
  change (ζ) (originalSignedCartanEquiv n σ ε H) i = _
  rw [originalSignedCartanEquiv_coordinates]
  cases he : ε i <;> simp [signedCoordinateChange, originalFullCoordinate, he]

/-- The ordered half-sum transported to any specified signed chamber. -/
theorem originalNativeFullRho_signed_ordered (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool)
    (b : Fin n → ℝ) (hb : StrictAnti (signedRealCoordinateChange σ ε b))
    (hpos : ∀ i, 0 < signedRealCoordinateChange σ ε b i) :
    originalNativeFullRho n b = ∑ i : Fin n, ((n : ℂ) - i.val) •
      (if ε i then originalFullCoordinate n (σ i) else -originalFullCoordinate n (σ i)) := by
  rw [originalNativeFullRho_signed_transport n σ ε b,
    originalNativeFullRho_ordered n _ hb hpos, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, originalSignedWeightEquiv_coordinate]

end ClassicalFPP.SectionFour
