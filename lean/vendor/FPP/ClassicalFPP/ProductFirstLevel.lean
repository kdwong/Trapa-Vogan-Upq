import ClassicalFPP.ProductLowestTypes
import ClassicalFPP.ProductSignature

noncomputable section

open Representation Langlands.RealCoveringGroups
open scoped TensorProduct

namespace ClassicalFPP

section Isotypic

variable {G H U Z V W : Type*} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (τ : Representation ℂ G U) (σ : Representation ℂ H Z)
  (ρ : Representation ℂ G V) (π : Representation ℂ H W)

/-- Tensor products of full factor-isotypic vectors lie in the product-isotypic space. -/
theorem tmul_mem_isotypic_externalTensor {v : V} {w : W}
    (hv : v ∈ isotypic τ ρ) (hw : w ∈ isotypic σ π) :
    v ⊗ₜ[ℂ] w ∈ isotypic
      (Representation.tprod (τ.comp (MonoidHom.fst G H)) (σ.comp (MonoidHom.snd G H)))
      (Representation.tprod (ρ.comp (MonoidHom.fst G H)) (π.comp (MonoidHom.snd G H))) := by
  obtain ⟨s, rfl⟩ := hv
  obtain ⟨t, rfl⟩ := hw
  induction s using TensorProduct.induction_on with
  | zero => simp [map_zero]
  | add s s' hs hs' => simpa only [map_add, TensorProduct.add_tmul] using Submodule.add_mem _ hs hs'
  | tmul f u =>
    induction t using TensorProduct.induction_on with
    | zero => simp [map_zero]
    | add t t' ht ht' => simpa only [map_add, TensorProduct.tmul_add] using Submodule.add_mem _ ht ht'
    | tmul g z =>
      refine ⟨externalTensorIntertwiningEquiv τ σ ρ π (f ⊗ₜ[ℂ] g) ⊗ₜ[ℂ]
        (u ⊗ₜ[ℂ] z), ?_⟩
      exact externalTensorIntertwiningEquiv_tmul τ σ ρ π f g u z

end Isotypic

section Tangent

variable {G H U Z P Q : Type*} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
  (τ : Representation ℂ G U) (σ : Representation ℂ H Z)
  (p : Representation ℂ G P) (q : Representation ℂ (G × H) Q)
  (α : IntertwiningMap (p.comp (MonoidHom.fst G H)) q)

private def externalTangentIntertwiner :
    IntertwiningMap
      (Representation.tprod ((τ.tprod p).comp (MonoidHom.fst G H))
        (σ.comp (MonoidHom.snd G H)))
      ((Representation.tprod (τ.comp (MonoidHom.fst G H))
        (σ.comp (MonoidHom.snd G H))).tprod q) := by
  let L := (TensorProduct.map (LinearMap.id : Module.End ℂ (U ⊗[ℂ] Z)) α.toLinearMap).comp
    (TensorProduct.rightComm ℂ U P Z).toLinearMap
  refine ⟨L, fun g => ?_⟩
  apply TensorProduct.ext'
  intro t z
  induction t using TensorProduct.induction_on with
  | zero => simp [L]
  | add t s ht hs => simpa only [TensorProduct.add_tmul, map_add] using congrArg₂ (· + ·) ht hs
  | tmul u v =>
    change ((τ g.1 u ⊗ₜ[ℂ] σ g.2 z) ⊗ₜ[ℂ] α (p g.1 v)) =
      ((τ g.1 u ⊗ₜ[ℂ] σ g.2 z) ⊗ₜ[ℂ] q g (α v))
    exact congrArg (fun y => (τ g.1 u ⊗ₜ[ℂ] σ g.2 z) ⊗ₜ[ℂ] y)
      (α.isIntertwining _ _ g v)

private theorem externalTangentIntertwiner_injective (hα : Function.Injective α) :
    Function.Injective (externalTangentIntertwiner τ σ p q α) :=
  (TensorProduct.map_injective_of_flat_flat LinearMap.id α.toLinearMap
    Function.injective_id hα).comp (TensorProduct.rightComm ℂ U P Z).injective

end Tangent

private theorem exists_nonisotropic_of_nondegenerate_restriction
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (g : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (S : Submodule ℂ W) (hS : S ≠ ⊥)
    (h : (g.domRestrict₁₂ S S).Nondegenerate) : ∃ w ∈ S, g w w ≠ 0 := by
  by_contra! hn
  have hz : g.domRestrict₁₂ S S = 0 :=
    sesquilinear_eq_zero_of_diagonal _ (fun w => hn w.val w.property)
  obtain ⟨w, hw, hw₀⟩ := S.ne_bot_iff.mp hS
  have he : (⟨w, hw⟩ : S) = 0 := h.1 _ (fun v => by rw [hz]; rfl)
  exact hw₀ (congrArg Subtype.val he)

section FirstLevel

variable {G H V W P Q ι κ : Type*} [Group G] [Group H]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
  {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
  [∀ i, FiniteDimensional ℂ (U i)]
  {Z : κ → Type*} [∀ j, AddCommGroup (Z j)] [∀ j, Module ℂ (Z j)]
  [∀ j, FiniteDimensional ℂ (Z j)] [∀ j, Nontrivial (Z j)]
  (τ : (i : ι) → Representation ℂ G (U i))
  (σ : (j : κ) → Representation ℂ H (Z j))
  (ρ : Representation ℂ G V) (π : Representation ℂ H W)
  (p : Representation ℂ G P) (q : Representation ℂ (G × H) Q)
  (α : IntertwiningMap (p.comp (MonoidHom.fst G H)) q) (hα : Function.Injective α)
  (c : ι → ℝ) (d : κ → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)

include α hα ha hb in
/-- Moving the first factor by its first noncompact level remains at the
first noncompact level of the product when the second factor is lowest. -/
theorem tmul_mem_firstLevel_externalTensor {j : κ} (hj : IsLowest σ π d j)
    {v : V} {w : W} (hv : v ∈ firstLevel τ ρ p c) (hw : w ∈ isotypic (σ j) π) :
    v ⊗ₜ[ℂ] w ∈ firstLevel (externalTensorTypes τ σ)
      (Representation.tprod (ρ.comp (MonoidHom.fst G H)) (π.comp (MonoidHom.snd G H)))
      q (fun ij => a * c ij.1 + b * d ij.2) := by
  let E := firstLevel (externalTensorTypes τ σ)
    (Representation.tprod (ρ.comp (MonoidHom.fst G H)) (π.comp (MonoidHom.snd G H)))
    q (fun ij => a * c ij.1 + b * d ij.2)
  have hle : firstLevel τ ρ p c ≤ E.comap ((TensorProduct.mk ℂ V W).flip w) := by
    unfold firstLevel
    refine iSup_le fun k => iSup_le fun hk => ?_
    obtain ⟨i, hi, hki⟩ := hk
    have hlow := (isLowest_externalTensor_iff τ σ ρ π c d ha hb i j).mpr ⟨hi, hj⟩
    have htype : (k, j) = (i, j) ∨ Occurs (externalTensorTypes τ σ (k, j))
        ((externalTensorTypes τ σ (i, j)).tprod q) := by
      rcases hki with rfl | hki
      · exact Or.inl rfl
      · right
        have hid : (IntertwiningMap.id (σ j)) ≠ 0 := by
          intro hz
          obtain ⟨z, hz₀⟩ := exists_ne (0 : Z j)
          exact hz₀ (DFunLike.congr_fun hz z)
        obtain ⟨f, hf⟩ := (occurs_externalTensor_iff (τ k) (σ j) ((τ i).tprod p) (σ j)).mpr
          ⟨hki, ⟨IntertwiningMap.id (σ j), hid⟩⟩
        let J := externalTangentIntertwiner (τ i) (σ j) p q α
        have hJ := externalTangentIntertwiner_injective (τ i) (σ j) p q α hα
        refine ⟨J.comp f, fun hz => hf ?_⟩
        apply IntertwiningMap.ext
        exact LinearMap.ext fun z => hJ ((DFunLike.congr_fun hz z).trans J.map_zero.symm)
    intro x hx
    exact isotypic_le_firstLevel (externalTensorTypes τ σ) _ q _ hlow htype
      (tmul_mem_isotypic_externalTensor (τ k) (σ j) ρ π hx hw)
  exact hle hv

include α hα ha hb in
/-- Opposite signs on a factor's first level persist on the product's first level. -/
theorem indefinite_firstLevel_externalTensor
    (f : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (g : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)
    (B : (V ⊗[ℂ] W) →ₗ⋆[ℂ] (V ⊗[ℂ] W) →ₗ[ℂ] ℂ) (hg : g.IsSymm)
    (hB : ∀ v w, B (v ⊗ₜ[ℂ] w) (v ⊗ₜ[ℂ] w) = f v v * g w w)
    (hf : IndefiniteOn f (firstLevel τ ρ p c))
    {j : κ} (hj : IsLowest σ π d j) (w : W)
    (hw : w ∈ isotypic (σ j) π) (hw₀ : g w w ≠ 0) :
    IndefiniteOn B (firstLevel (externalTensorTypes τ σ)
      (Representation.tprod (ρ.comp (MonoidHom.fst G H)) (π.comp (MonoidHom.snd G H)))
      q (fun ij => a * c ij.1 + b * d ij.2)) := by
  apply indefiniteOn_of_tensor_diagonal f g B hg hB hf w hw₀
  exact fun v hv => tmul_mem_firstLevel_externalTensor τ σ ρ π p q α hα c d ha hb hj hv hw

include ha hb in
/-- Signature transfer for the actual direct sum of the two factor tangent
representations. Nondegeneracy supplies a nonisotropic lowest-type vector. -/
theorem indefinite_externalTensor_productTangent
    {P₂ : Type*} [AddCommGroup P₂] [Module ℂ P₂] (p₂ : Representation ℂ H P₂)
    (f : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (g : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)
    (B : (V ⊗[ℂ] W) →ₗ⋆[ℂ] (V ⊗[ℂ] W) →ₗ[ℂ] ℂ) (hg : g.IsSymm)
    (hB : ∀ v w, B (v ⊗ₜ[ℂ] w) (v ⊗ₜ[ℂ] w) = f v v * g w w)
    (hf : IndefiniteOn f (firstLevel τ ρ p c))
    {j : κ} (hj : IsLowest σ π d j)
    (hgj : (g.domRestrict₁₂ (isotypic (σ j) π) (isotypic (σ j) π)).Nondegenerate) :
    IndefiniteOn B (firstLevel (externalTensorTypes τ σ)
      (Representation.tprod (ρ.comp (MonoidHom.fst G H)) (π.comp (MonoidHom.snd G H)))
      (Representation.prod (p.comp (MonoidHom.fst G H)) (p₂.comp (MonoidHom.snd G H)))
      (fun ij => a * c ij.1 + b * d ij.2)) := by
  have hS : isotypic (σ j) π ≠ ⊥ := by
    intro hz
    obtain ⟨f, hf⟩ := hj.1
    apply hf
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    change f z = 0
    have hm : f z ∈ isotypic (σ j) π := ⟨f ⊗ₜ[ℂ] z, rfl⟩
    simpa only [hz, Submodule.mem_bot] using hm
  obtain ⟨w, hw, hw₀⟩ := exists_nonisotropic_of_nondegenerate_restriction g _ hS hgj
  let β : IntertwiningMap (p.comp (MonoidHom.fst G H))
      (Representation.prod (p.comp (MonoidHom.fst G H)) (p₂.comp (MonoidHom.snd G H))) :=
    ⟨LinearMap.inl ℂ P P₂, fun k => by ext x <;> simp⟩
  exact indefinite_firstLevel_externalTensor τ σ ρ π p _ β
    (fun x y h => congrArg Prod.fst h) c d ha hb f g B hg hB hf hj w hw hw₀

end FirstLevel

section TangentInclusions

variable {G H U Z P Q R : Type*} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
  [AddCommGroup R] [Module ℂ R]
  (τ : Representation ℂ G U) (σ : Representation ℂ H Z)

/-- The left-factor tangent inclusion, with the established equivariance proof. -/
def externalTensorLeftTangentIntertwiner (p : Representation ℂ G P)
    (q : Representation ℂ (G × H) Q)
    (α : IntertwiningMap (p.comp (MonoidHom.fst G H)) q) :
    IntertwiningMap
      (Representation.tprod ((τ.tprod p).comp (MonoidHom.fst G H))
        (σ.comp (MonoidHom.snd G H)))
      ((Representation.tprod (τ.comp (MonoidHom.fst G H))
        (σ.comp (MonoidHom.snd G H))).tprod q) :=
  externalTangentIntertwiner τ σ p q α

theorem externalTensorLeftTangentIntertwiner_injective (p : Representation ℂ G P)
    (q : Representation ℂ (G × H) Q)
    (α : IntertwiningMap (p.comp (MonoidHom.fst G H)) q) (hα : Function.Injective α) :
    Function.Injective (externalTensorLeftTangentIntertwiner τ σ p q α) :=
  externalTangentIntertwiner_injective τ σ p q α hα

/-- The right-factor tangent inclusion follows from tensor associativity. -/
def externalTensorRightTangentIntertwiner (p : Representation ℂ H R)
    (q : Representation ℂ (G × H) Q)
    (α : IntertwiningMap (p.comp (MonoidHom.snd G H)) q) :
    IntertwiningMap
      (Representation.tprod (τ.comp (MonoidHom.fst G H))
        ((σ.tprod p).comp (MonoidHom.snd G H)))
      ((Representation.tprod (τ.comp (MonoidHom.fst G H))
        (σ.comp (MonoidHom.snd G H))).tprod q) :=
  (α.lTensor (Representation.tprod (τ.comp (MonoidHom.fst G H))
    (σ.comp (MonoidHom.snd G H)))).comp
      (Representation.TensorProduct.assoc (τ.comp (MonoidHom.fst G H))
        (σ.comp (MonoidHom.snd G H)) (p.comp (MonoidHom.snd G H))).symm.toIntertwiningMap

theorem externalTensorRightTangentIntertwiner_injective (p : Representation ℂ H R)
    (q : Representation ℂ (G × H) Q)
    (α : IntertwiningMap (p.comp (MonoidHom.snd G H)) q) (hα : Function.Injective α) :
    Function.Injective (externalTensorRightTangentIntertwiner τ σ p q α) :=
  (TensorProduct.map_injective_of_flat_flat LinearMap.id α.toLinearMap
    Function.injective_id hα).comp (TensorProduct.assoc ℂ U Z R).symm.injective

end TangentInclusions

end ClassicalFPP
