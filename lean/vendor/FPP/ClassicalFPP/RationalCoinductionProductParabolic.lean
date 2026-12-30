import ClassicalFPP.ProductRestrictionPoints
import AlgebraicFPP.ProductPresentation
import ClassicalFPP.LieRangePair
import ClassicalFPP.CanonicalProductPairTensor
import ClassicalFPP.RationalCoinducedFiniteSupport
import ClassicalFPP.PairRestrictedDualRestriction

/-! The product parabolic and the tensor of the two inducing evaluations. -/

noncomputable section

open LieAlgebra TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option Elab.async false

namespace ClassicalFPP.RationalCoinduction

universe u

variable {A B g h : Type u} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (p : LieSubalgebra ℂ g) (q : LieSubalgebra ℂ h)

local notation "Cprod" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "jp" => p.incl.prodMap q.incl

private theorem product_inclusion_injective : Function.Injective (jp) := by
  intro x y he
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))

/-- The inclusions identify the product of the two parabolic Lie algebras
with a Lie subalgebra of the product ambient algebra. -/
def productParabolicEquiv : (p × q) ≃ₗ⁅ℂ⁆ LieHom.range (jp) :=
  LieEquiv.ofInjective jp (product_inclusion_injective p q)

variable (Pp : GKCoordinates (ℂ ⊗[ℝ] A) p) [Pp.Presentation] (Qq : GKCoordinates (ℂ ⊗[ℝ] B) q) [Qq.Presentation]

local notation "Ep" => productParabolicEquiv p q
local notation "Qprod" => productPairCoordinates (A₁ := A) (A₂ := B) Pp Qq

/-- The compact inclusion and adjoint coaction on the product parabolic,
transported along its inclusion into the ambient Lie algebra. -/
abbrev productParabolicPair :=
  RationalInduction.lieRangePair (A := Cprod) (jp) (product_inclusion_injective p q) (Qprod)

/-- The compact differential of the transported product parabolic maps
to the compact differential of the product ambient pair. -/
theorem productParabolicPair_inclusion
    (P : GKCoordinates (ℂ ⊗[ℝ] A) g) [P.Presentation] (Q : GKCoordinates (ℂ ⊗[ℝ] B) h) [Q.Presentation]
    (hp : p.incl.comp Pp.inclusion = P.inclusion)
    (hq : q.incl.comp Qq.inclusion = Q.inclusion) :
    (LieHom.range (jp)).incl.comp (productParabolicPair p q Pp Qq).inclusion =
      (productPairCoordinates P Q).inclusion := by
  apply LieHom.ext
  intro x
  have hleft : ∀ d, p.incl (Pp.inclusion d) = P.inclusion d := fun d ↦
    DFunLike.congr_fun hp d
  have hright : ∀ d, q.incl (Qq.inclusion d) = Q.inclusion d := fun d ↦
    DFunLike.congr_fun hq d
  exact Prod.ext (hleft _) (hright _)



/-- The compact tangents giving the two gradings combine to a compact
tangent of the product pair. -/
theorem exists_product_grading_tangent
    (P : GKCoordinates (ℂ ⊗[ℝ] A) g) [P.Presentation] (Q : GKCoordinates (ℂ ⊗[ℝ] B) h) [Q.Presentation]
    (z : p) (w : q) (d₁ : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
    (d₂ : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B))
    (h₁ : P.inclusion d₁ = (z : g)) (h₂ : Q.inclusion d₂ = (w : h)) :
    ∃ d : AlgebraicGroupLieAlgebra ℂ Cprod,
      (productPairCoordinates P Q).inclusion d = (jp) (z, w) := by
  let r₁ := productPairCoordinates_leftRestriction P Q
  let r₂ := productPairCoordinates_rightRestriction P Q
  have he₁ : (productPairCoordinates P Q).inclusion (r₁.tangent d₁) = (P.inclusion d₁, 0) :=
    (DFunLike.congr_fun r₁.inclusion_eq d₁).symm
  have he₂ : (productPairCoordinates P Q).inclusion (r₂.tangent d₂) = (0, Q.inclusion d₂) :=
    (DFunLike.congr_fun r₂.inclusion_eq d₂).symm
  refine ⟨r₁.tangent d₁ + r₂.tangent d₂, ?_⟩
  rw [map_add, he₁, he₂, h₁, h₂, LieHom.prodMap_apply]
  simp


private abbrev productCoordinateSeparation (A B : Type u)
    [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B] : Prop :=
  AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] B))

/-- The external tensor product of the inducing modules on the product
parabolic. -/
def productParabolicCoefficient (hSep : productCoordinateSeparation A B)
    (Z : Representations.{u} Pp) (W : Representations.{u} Qq) :
    Representations.{u} (productParabolicPair p q Pp Qq) := by
  refine Representations.inflate (Ep).symm.toLieHom ?_ ?_ (productPairTensor Pp Qq hSep Z W)
  · apply LieHom.ext
    intro x
    exact (Ep).symm_apply_apply ((Qprod).inclusion x)
  · let _ := (Qprod).adjoint
    let _ := (productParabolicPair p q Pp Qq).adjoint
    exact (transportHom (A := Cprod) (Qprod).adjoint (Ep).symm.toLinearEquiv).map_coact


variable (hC : productCoordinateSeparation A B)
  (Z : Representations.{u} Pp) (W : Representations.{u} Qq)

/-- Transport along the Lie inclusion leaves the rational coaction
of the two compact factors unchanged. -/
theorem productParabolicCoefficient_coaction :
    (productParabolicCoefficient p q Pp Qq hC Z W).coaction =
      (productPairTensor Pp Qq hC Z W).coaction := by
  unfold productParabolicCoefficient
  rw [Representations.inflate_coaction]

/-- The sum of the factor compact gradings acts on the product
inducing coefficient by the sum of their scalar eigenvalues. -/
theorem productParabolicCoefficient_grading
    (z : p) (w : q) (s t : ℂ)
    (hs : ∀ v, Z.action z v = s • v)
    (ht : ∀ v, W.action w v = t • v)
    (v : (productParabolicCoefficient p q Pp Qq hC Z W).V) :
    (productParabolicCoefficient p q Pp Qq hC Z W).action (Ep (z, w)) v = (s + t) • v := by
  change (productPairTensor Pp Qq hC Z W).action ((Ep).symm (Ep (z, w))) v = _
  rw [(Ep).symm_apply_apply]
  induction v using TensorProduct.induction_on with
  | zero => rw [map_zero, smul_zero]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | tmul x y =>
    rw [productPairTensor_action_tmul, hs, ht, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, add_smul]

variable {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {Q : GKCoordinates (ℂ ⊗[ℝ] B) h} [Q.Presentation]
  (X : Representations.{u} P) (Y : Representations.{u} Q)

local notation "T" => productPairTensor P Q hC X Y
local notation "S" => productParabolicCoefficient p q Pp Qq hC Z W

/-- The product of two parabolic maps intertwines the product parabolic.
In particular the two coinduction counits give an inducing map on the
external tensor product of the two rational coinduced modules. -/
theorem productParabolic_map_intertwines
    (f : X.V →ₗ[ℂ] Z.V) (k : Y.V →ₗ[ℂ] W.V)
    (hf : Representations.IntertwinesRestriction p.incl LinearMap.id X Z f)
    (hk : Representations.IntertwinesRestriction q.incl LinearMap.id Y W k) :
    Representations.IntertwinesRestriction (LieHom.range (jp)).incl LinearMap.id
      (T) (S) (TensorProduct.map f k) := by
  let F := TensorProduct.map f k
  refine ⟨?_, ?_⟩
  · intro a
    obtain ⟨b, rfl⟩ := (Ep).surjective a
    have hActions : F.comp ((T).action ((b.1 : g), (b.2 : h))) =
        ((productPairTensor Pp Qq hC Z W).action b).comp F := by
      apply TensorProduct.ext'
      intro v w
      change F ((T).action ((b.1 : g), (b.2 : h)) (v ⊗ₜ[ℂ] w)) =
        (productPairTensor Pp Qq hC Z W).action b (f v ⊗ₜ[ℂ] k w)
      rw [productPairTensor_action_tmul P Q hC X Y,
        productPairTensor_action_tmul Pp Qq hC Z W]
      simp only [F, map_add, TensorProduct.map_tmul]
      exact congrArg₂ (· + ·)
        (congrArg (fun x : Z.V ↦ x ⊗ₜ[ℂ] k w) (hf.1 b.1 v))
        (congrArg (fun y : W.V ↦ f v ⊗ₜ[ℂ] y) (hk.1 b.2 w))
    intro v
    change F ((T).action ((b.1 : g), (b.2 : h)) v) =
      (productPairTensor Pp Qq hC Z W).action ((Ep).symm (Ep b)) (F v)
    rw [(Ep).symm_apply_apply]
    exact LinearMap.congr_fun hActions v
  · have hf' : f.rTensor (ℂ ⊗[ℝ] A) ∘ₗ X.coact = Z.coact ∘ₗ f := hf.2.symm
    have hk' : k.rTensor (ℂ ⊗[ℝ] B) ∘ₗ Y.coact = W.coact ∘ₗ k := hk.2.symm
    symm
    apply colinear_of_algebraicPoints hC (c := (T).coaction) (d := (S).coaction) F
    intro a
    rw [productParabolicCoefficient_coaction]
    have h : F.comp (atPoint (B := Cprod) a (T).coaction) =
        (atPoint (B := Cprod) a (productPairTensor Pp Qq hC Z W).coaction).comp F := by
      apply TensorProduct.ext'
      intro v w
      change F (atPoint (B := Cprod) a (T).coaction (v ⊗ₜ[ℂ] w)) =
        atPoint (B := Cprod) a (productPairTensor Pp Qq hC Z W).coaction (f v ⊗ₜ[ℂ] k w)
      rw [productPairTensor_atPoint P Q hC X Y, productPairTensor_atPoint Pp Qq hC Z W]
      exact congrArg₂ (fun x y ↦ x ⊗ₜ[ℂ] y) (atPoint_natural _ f hf' v).symm
        (atPoint_natural _ k hk' w).symm
    exact LinearMap.congr_fun h


section RestrictedCounit

local notation "Sp" => productParabolicCoefficient p q Pp Qq hC Z W

variable (R : Representations.{u} (productPairCoordinates P Q))
  (e : R.V →ₗ[ℂ] Z.V ⊗[ℂ] W.V)
  (he : Representations.IntertwinesRestriction (LieHom.range (p.incl.prodMap q.incl)).incl
    LinearMap.id R (productParabolicCoefficient p q Pp Qq hC Z W) e)

include he in
/-- The joint inducing evaluation intertwines the Lie action of the
first parabolic on the first coefficient. -/
theorem productParabolic_intertwines_left_lie (z : p) (v : R.V) :
    e (R.action ((z : g), 0) v) = TensorProduct.map (Z.action z) LinearMap.id (e v) := by
  have hAction (t : Z.V ⊗[ℂ] W.V) :
      (productPairTensor Pp Qq hC Z W).action (z, (0 : q)) t =
        TensorProduct.map (Z.action z) LinearMap.id t := by
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [productPairTensor_action_tmul Pp Qq hC Z W, map_zero W.action,
        LinearMap.zero_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        TensorProduct.tmul_zero, add_zero]
  have h' := he.1 (Ep (z, 0)) v
  change e (R.action ((z : g), 0) v) =
    (productPairTensor Pp Qq hC Z W).action ((Ep).symm (Ep (z, 0))) (e v) at h'
  rw [(Ep).symm_apply_apply, hAction] at h'
  exact h'

include he in
/-- The joint inducing evaluation intertwines the Lie action of the
second parabolic on the second coefficient. -/
theorem productParabolic_intertwines_right_lie (z : q) (v : R.V) :
    e (R.action (0, (z : h)) v) = TensorProduct.map LinearMap.id (W.action z) (e v) := by
  have hAction (t : Z.V ⊗[ℂ] W.V) :
      (productPairTensor Pp Qq hC Z W).action ((0 : p), z) t =
        TensorProduct.map LinearMap.id (W.action z) t := by
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [productPairTensor_action_tmul Pp Qq hC Z W, map_zero Z.action,
        LinearMap.zero_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        TensorProduct.zero_tmul, zero_add]
  have h' := he.1 (Ep (0, z)) v
  change e (R.action (0, (z : h)) v) =
    (productPairTensor Pp Qq hC Z W).action ((Ep).symm (Ep (0, z))) (e v) at h'
  rw [(Ep).symm_apply_apply, hAction] at h'
  exact h'

private theorem productParabolic_counit_atPoint
    {D V : Type*} [CommRing D] [Bialgebra ℂ D]
    [AddCommGroup V] [Module ℂ V] (d : TauCeti.Comodule ℂ D V) :
    atPoint (Bialgebra.counitAlgHom ℂ D) d = LinearMap.id := by
  let _ := d
  apply LinearMap.ext
  intro x
  exact counit_component x

include he in
/-- The joint inducing evaluation intertwines the first compact factor. -/
theorem productParabolic_intertwines_left_compact
    (k : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) (v : R.V) :
    e (atPoint (B := Cprod) (k.comp (productCoordinateFst A B).toAlgHom) R.coaction v) =
      TensorProduct.map (atPoint k Z.coaction) (LinearMap.id : W.V →ₗ[ℂ] W.V) (e v) := by
  let a : Cprod →ₐ[ℂ] ℂ := k.comp (productCoordinateFst A B).toAlgHom
  have hi : a.comp (productCoordinateInl A B).toAlgHom = k := by
    apply AlgHom.ext
    intro x
    exact congrArg k (DFunLike.congr_fun (productCoordinateFst_inl A B) x)
  have hj : a.comp (productCoordinateInr A B).toAlgHom =
      Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] B) := by
    apply AlgHom.ext
    intro x
    exact (congrArg k (DFunLike.congr_fun (productCoordinateFst_inr A B) x)).trans (k.commutes _)
  let d : TauCeti.Comodule ℂ Cprod (Z.V ⊗[ℂ] W.V) := (productPairTensor Pp Qq hC Z W).coaction
  have hh : atPoint (B := Cprod) a d =
      TensorProduct.map (atPoint k Z.coaction) (LinearMap.id : W.V →ₗ[ℂ] W.V) := by
    apply TensorProduct.ext'
    intro x y
    have hx := congrArg (fun k' : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ ↦ atPoint k' Z.coaction x) hi
    have hy := (congrArg (fun k' : (ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ ↦ atPoint k' W.coaction y) hj).trans
      (LinearMap.congr_fun (productParabolic_counit_atPoint W.coaction) y)
    exact ((productPairTensor_atPoint Pp Qq hC Z W a x y).trans
      (congrArg₂ (fun (u : Z.V) (v : W.V) ↦ u ⊗ₜ[ℂ] v) hx hy)).trans
      (TensorProduct.map_tmul _ _ x y).symm
  have heComp : e.rTensor Cprod ∘ₗ R.coact = (Sp).coact ∘ₗ e := he.2.symm
  change e.rTensor Cprod ∘ₗ R.coact = (Sp).coaction.coact ∘ₗ e at heComp
  rw [productParabolicCoefficient_coaction] at heComp
  have heVal : TensorProduct.map e (LinearMap.id : Cprod →ₗ[ℂ] Cprod) (R.coact v) =
      d.coact (e v) := LinearMap.congr_fun heComp v
  calc
    _ = LinearMap.tensorComponent a.toLinearMap
        (TensorProduct.map e (LinearMap.id : Cprod →ₗ[ℂ] Cprod) (R.coact v)) :=
      (LinearMap.tensorComponent_map a.toLinearMap e (LinearMap.id : Cprod →ₗ[ℂ] Cprod)
        (R.coact v)).symm
    _ = atPoint (B := Cprod) a d (e v) :=
      congrArg (LinearMap.tensorComponent a.toLinearMap) heVal
    _ = _ := LinearMap.congr_fun hh (e v)

include he in
/-- The joint inducing evaluation intertwines the second compact factor. -/
theorem productParabolic_intertwines_right_compact
    (k : (ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ) (v : R.V) :
    e (atPoint (B := Cprod) (k.comp (productCoordinateSnd A B).toAlgHom) R.coaction v) =
      TensorProduct.map (LinearMap.id : Z.V →ₗ[ℂ] Z.V) (atPoint k W.coaction) (e v) := by
  let a : Cprod →ₐ[ℂ] ℂ := k.comp (productCoordinateSnd A B).toAlgHom
  have hi : a.comp (productCoordinateInl A B).toAlgHom =
      Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] A) := by
    apply AlgHom.ext
    intro x
    exact (congrArg k (DFunLike.congr_fun (productCoordinateSnd_inl A B) x)).trans (k.commutes _)
  have hj : a.comp (productCoordinateInr A B).toAlgHom = k := by
    apply AlgHom.ext
    intro x
    exact congrArg k (DFunLike.congr_fun (productCoordinateSnd_inr A B) x)
  let d : TauCeti.Comodule ℂ Cprod (Z.V ⊗[ℂ] W.V) := (productPairTensor Pp Qq hC Z W).coaction
  have hh : atPoint (B := Cprod) a d =
      TensorProduct.map (LinearMap.id : Z.V →ₗ[ℂ] Z.V) (atPoint k W.coaction) := by
    apply TensorProduct.ext'
    intro x y
    have hx := (congrArg (fun k' : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ ↦ atPoint k' Z.coaction x) hi).trans
      (LinearMap.congr_fun (productParabolic_counit_atPoint Z.coaction) x)
    have hy := congrArg (fun k' : (ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ ↦ atPoint k' W.coaction y) hj
    exact ((productPairTensor_atPoint Pp Qq hC Z W a x y).trans
      (congrArg₂ (fun (u : Z.V) (v : W.V) ↦ u ⊗ₜ[ℂ] v) hx hy)).trans
      (TensorProduct.map_tmul _ _ x y).symm
  have heComp : e.rTensor Cprod ∘ₗ R.coact = (Sp).coact ∘ₗ e := he.2.symm
  change e.rTensor Cprod ∘ₗ R.coact = (Sp).coaction.coact ∘ₗ e at heComp
  rw [productParabolicCoefficient_coaction] at heComp
  have heVal : TensorProduct.map e (LinearMap.id : Cprod →ₗ[ℂ] Cprod) (R.coact v) =
      d.coact (e v) := LinearMap.congr_fun heComp v
  calc
    _ = LinearMap.tensorComponent a.toLinearMap
        (TensorProduct.map e (LinearMap.id : Cprod →ₗ[ℂ] Cprod) (R.coact v)) :=
      (LinearMap.tensorComponent_map a.toLinearMap e (LinearMap.id : Cprod →ₗ[ℂ] Cprod)
        (R.coact v)).symm
    _ = atPoint (B := Cprod) a d (e v) :=
      congrArg (LinearMap.tensorComponent a.toLinearMap) heVal
    _ = _ := LinearMap.congr_fun hh (e v)

include he in
/-- Evaluation for the first compact restriction agrees with evaluation at the inserted point. -/
theorem productParabolic_leftRestrictedPoint
    (k : (ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ) (v : R.V) :
    e (atPoint k (leftProductPairRestriction (C := Cprod) (D := ℂ ⊗[ℝ] A)
      (P := productPairCoordinates (A₁ := A) (A₂ := B) P Q) P
      (productPairCoordinates_leftRestriction (A₁ := A) (A₂ := B) P Q) R).coaction v) =
      TensorProduct.map (atPoint k Z.coaction) LinearMap.id (e v) := by
  exact (congrArg e (Representations.leftProductPairRestriction_atPoint (D := ℂ ⊗[ℝ] A) (F := Cprod)
    (T₀ := productPairCoordinates (A₁ := A) (A₂ := B) P Q) P
    (productPairCoordinates_leftRestriction (A₁ := A) (A₂ := B) P Q) R k v)).trans
    (productParabolic_intertwines_left_compact
      (A := A) (B := B) p q Pp Qq hC Z W R e he k v)

include he in
/-- Evaluation for the second compact restriction agrees with evaluation at the inserted point. -/
theorem productParabolic_rightRestrictedPoint
    (k : (ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ) (v : R.V) :
    e (atPoint k (rightProductPairRestriction (C := Cprod) (D := ℂ ⊗[ℝ] B)
      (P := productPairCoordinates (A₁ := A) (A₂ := B) P Q) Q
      (productPairCoordinates_rightRestriction (A₁ := A) (A₂ := B) P Q) R).coaction v) =
      TensorProduct.map LinearMap.id (atPoint k W.coaction) (e v) := by
  exact (congrArg e (Representations.rightProductPairRestriction_atPoint (D := ℂ ⊗[ℝ] B) (F := Cprod)
    (T₀ := productPairCoordinates (A₁ := A) (A₂ := B) P Q) Q
    (productPairCoordinates_rightRestriction (A₁ := A) (A₂ := B) P Q) R k v)).trans
    (productParabolic_intertwines_right_compact
      (A := A) (B := B) p q Pp Qq hC Z W R e he k v)

end RestrictedCounit

end ClassicalFPP.RationalCoinduction
