import SharedGK.Modules.Basic
import ClassicalFPP.PairHecke
import ClassicalFPP.FullHecke
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section

open WithConv
open scoped TensorProduct DirectSum RingTheory.LinearMap

namespace ClassicalFPP.PairHecke

variable {C ι g : Type*} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (P : GKCoordinates C g) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ℛ" => (CompactHecke.algebra D : Type _)
local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)
local notation "T" => U ⊗[ℂ] ℛ
local notation "ℋw" => (weakAlgebra D hD hfin P hP : Type _)
local notation "ρU" => EnvelopingCoaction.algebraMap P.adjoint hP
local notation "c" => coefficientMap D hD hfin
local notation "𝓣" => ofTensor D hD hfin P hP
local notation "e" => tensorEquiv D hD hfin P hP
local notation "F" => HeckeOperators.tensorOperator (R := ℛ) ρU c

private def rightCompactTensor (f : C⋆) : Module.End ℂ T :=
  (CompactHecke.rightMul D f).lTensor U

omit [DecidableEq ι] in
private theorem rightCompactTensor_comp (f k : C⋆) (x : T) :
    rightCompactTensor D k (rightCompactTensor D f x) = rightCompactTensor D (f * k) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u p =>
    apply congrArg (fun z : ℛ ↦ u ⊗ₜ[ℂ] z)
    exact Subtype.ext (mul_assoc (p : C⋆) f k)

private theorem rightCompactTensor_eq (z : T) (f : ℛ) :
    F z (1 ⊗ₜ[ℂ] f) = rightCompactTensor D (f : C⋆) z := by
  rw [HeckeOperators.tensorOperator_apply_right,
    HeckeOperators.rightEnveloping_one (C := C) (R := ℛ) ρU c (coefficientMap_one D hD hfin), LinearMap.id_apply]
  rfl

private def transportRight (G : Module.End ℂ T) : Module.End ℂ ℋw :=
  LinearMap.comp 𝓣 (LinearMap.comp G (LinearEquiv.toLinearMap (LinearEquiv.symm e)))

private theorem transportRight_ofTensor (G : Module.End ℂ T) (z : T) :
    transportRight D hD hfin P hP G (𝓣 z) = 𝓣 (G z) :=
  congrArg (fun w ↦ 𝓣 (G w)) (LinearEquiv.symm_apply_apply e z)

/-- Right convolution by an arbitrary functional on the compact coordinate coalgebra. -/
def rightCompact (f : C⋆) : Module.End ℂ ℋw :=
  transportRight D hD hfin P hP (rightCompactTensor D f)

/-- The right enveloping action on the ordered Hecke algebra. -/
def rightEnveloping (u : U) : Module.End ℂ ℋw :=
  transportRight D hD hfin P hP (HeckeOperators.rightEnveloping (C := C) (R := ℛ) ρU c u)

private theorem ofTensor_mul_compact (z : T) (f : ℛ) :
    𝓣 (rightCompactTensor D (f : C⋆) z) = 𝓣 z * 𝓣 (1 ⊗ₜ[ℂ] f) :=
  (congrArg 𝓣 (rightCompactTensor_eq D hD hfin P hP z f)).symm.trans
    (ofTensor_mul D hD hfin P hP z (1 ⊗ₜ[ℂ] f))

private theorem tensorOperator_apply_compact (z : T) (u : U) (f : ℛ) :
    F z (u ⊗ₜ[ℂ] f) =
      rightCompactTensor D (f : C⋆) (HeckeOperators.rightEnveloping (R := ℛ) ρU c u z) := by
  rw [HeckeOperators.tensorOperator_apply_right (C := C) (R := ℛ) ρU c]
  rfl

private theorem ofTensor_mul_pure (z : T) (u : U) (f : ℛ) :
    𝓣 (rightCompactTensor D (f : C⋆) (HeckeOperators.rightEnveloping (R := ℛ) ρU c u z)) =
      𝓣 z * 𝓣 (u ⊗ₜ[ℂ] f) := by
  rw [← tensorOperator_apply_compact D hD hfin P hP z u f, ofTensor_mul]

theorem rightCompact_eq_mul (f : C⋆) (x : ℋw) :
    ∃ s : Finset ι, ∀ t, s ⊆ t →
      rightCompact D hD hfin P hP f x =
        x * 𝓣 (1 ⊗ₜ[ℂ] CompactHecke.rightMul D f (CompactHecke.localUnit D hD t)) := by
  obtain ⟨z, rfl⟩ := ofTensor_surjective D hD hfin P hP x
  obtain ⟨s, hs⟩ := exists_right_localUnit D hD hfin P hP (𝓣 z)
  refine ⟨s, fun t ht ↦ ?_⟩
  let p := CompactHecke.localUnit D hD t
  let r := CompactHecke.rightMul D f p
  have h : rightCompactTensor D (p : C⋆) z = z :=
    ofTensor_injective D hD hfin P hP
      ((ofTensor_mul_compact D hD hfin P hP z p).trans (hs t ht))
  have hr : rightCompactTensor D f z = rightCompactTensor D (r : C⋆) z :=
    (congrArg (rightCompactTensor D f) h).symm.trans (rightCompactTensor_comp D (p : C⋆) f z)
  exact (transportRight_ofTensor D hD hfin P hP (rightCompactTensor D f) z).trans <|
    (congrArg 𝓣 hr).trans (ofTensor_mul_compact D hD hfin P hP z r)

theorem rightEnveloping_eq_mul (u : U) (x : ℋw) :
    ∃ s : Finset ι, ∀ t, s ⊆ t →
      rightEnveloping D hD hfin P hP u x = x * 𝓣 (u ⊗ₜ[ℂ] CompactHecke.localUnit D hD t) := by
  obtain ⟨z, rfl⟩ := ofTensor_surjective D hD hfin P hP x
  let G := HeckeOperators.rightEnveloping (R := ℛ) ρU c u
  let w := G z
  obtain ⟨s, hs⟩ := exists_right_localUnit D hD hfin P hP (𝓣 w)
  refine ⟨s, fun t ht ↦ ?_⟩
  let p := CompactHecke.localUnit D hD t
  have h : 𝓣 w = 𝓣 (rightCompactTensor D (p : C⋆) w) :=
    ((ofTensor_mul_compact D hD hfin P hP w p).trans (hs t ht)).symm
  exact (transportRight_ofTensor D hD hfin P hP G z).trans
    (h.trans (ofTensor_mul_pure D hD hfin P hP z u p))

private def fullEmbed : T →ₗ[ℂ] U ⊗[ℂ] C⋆ :=
  (CompactHecke.algebra D).toSubmodule.subtype.lTensor U

omit [DecidableEq ι] in
private theorem fullEmbed_injective : Function.Injective (fullEmbed (g := g) D) := by
  let i := (CompactHecke.algebra D).toSubmodule.subtype
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (CompactHecke.algebra D).toSubmodule.ker_subtype
  have h : (r.lTensor U).comp (fullEmbed (g := g) D) = LinearMap.id := by
    apply TensorProduct.ext'
    intro u f
    change u ⊗ₜ[ℂ] r (i f) = u ⊗ₜ[ℂ] f
    exact congrArg (fun p : ℛ ↦ u ⊗ₜ[ℂ] p) (LinearMap.congr_fun hr f)
  exact Function.LeftInverse.injective (fun x ↦ LinearMap.congr_fun h x)

omit [DecidableEq ι] in
private theorem fullEmbed_rightCompact (f : C⋆) (x : T) :
    fullEmbed (g := g) D (rightCompactTensor D f x) =
      FullHecke.product ρU (fullEmbed (g := g) D x) (1 ⊗ₜ[ℂ] f) := by
  rw [FullHecke.product_right_compact (C := C) ρU]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u p => rfl

private theorem fullEmbed_rightEnveloping (u : U) (x : T) :
    fullEmbed (g := g) D (HeckeOperators.rightEnveloping (R := ℛ) ρU c u x) =
      FullHecke.product ρU (fullEmbed (g := g) D x) (u ⊗ₜ[ℂ] (1 : C⋆)) := by
  rw [FullHecke.product_right_enveloping (C := C) ρU]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v p =>
    simp only [fullEmbed, LinearMap.lTensor_tmul, HeckeOperators.rightEnveloping_tmul]
    generalize ρU u = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul w a => rfl

/-- The right change of order on compact tensors follows by embedding into the full convolution dual. -/
theorem rightChangeOrderTensor (f : C⋆) (u : U) (x : T) (s : Finset (U × C))
    (hs : ρU u = ∑ i ∈ s, i.1 ⊗ₜ[ℂ] i.2) :
    HeckeOperators.rightEnveloping (R := ℛ) ρU c u (rightCompactTensor D f x) =
      ∑ i ∈ s, rightCompactTensor D (FullHecke.coefficient f i.2)
        (HeckeOperators.rightEnveloping (R := ℛ) ρU c i.1 x) := by
  have hcoassoc (v : U) :
      TensorProduct.assoc ℂ U C C ((ρU).toLinearMap.rTensor C (ρU v)) =
        (Coalgebra.comul (R := ℂ)).lTensor U (ρU v) := by
    let _ := EnvelopingCoaction.comodule P.adjoint hP
    exact TauCeti.Comodule.coassoc_apply v
  apply fullEmbed_injective (g := g) D
  simp only [map_sum, fullEmbed_rightEnveloping D hD hfin P hP, fullEmbed_rightCompact D P hP]
  exact FullHecke.right_change_order ρU hcoassoc (fullEmbed (g := g) D x) f u s hs

section Quotient

local notation "ℋ" => algebra D hD hfin P hP
local notation "q" => quotient D hD hfin P hP
local notation "𝕀" => differentialIdeal D hD hfin P hP
local notation "h𝕀" => ideal_smul_mem D hD hfin P hP 𝕀

private def descendRight (G : Module.End ℂ ℋw)
    (hG : ∀ x, ∃ y, G x = x * y) : Module.End ℂ ℋ := by
  let Q : ℋw →ₗ[ℂ] ℋ := { toFun := q, map_add' := map_add q, map_smul' := map_smul q }
  refine LinearIdealQuotient.liftLinear 𝕀 h𝕀 (Q.comp G) ?_
  intro x hx
  obtain ⟨y, hy⟩ := hG x
  change q (G x) = 0
  rw [hy]
  exact (LinearIdealQuotient.mk_eq_zero 𝕀 h𝕀 _).2 (TwoSidedIdeal.mul_mem_right 𝕀 x y hx)

private theorem descendRight_quotient (G : Module.End ℂ ℋw)
    (hG : ∀ x, ∃ y, G x = x * y) (x : ℋw) :
    descendRight D hD hfin P hP G hG (q x) = q (G x) := rfl

/-- Right convolution descends to the Hecke algebra of the pair. -/
def rightCompactQuotient (f : C⋆) : Module.End ℂ ℋ :=
  descendRight D hD hfin P hP (rightCompact D hD hfin P hP f) fun x ↦ by
    obtain ⟨s, hs⟩ := rightCompact_eq_mul D hD hfin P hP f x
    exact ⟨_, hs s le_rfl⟩

/-- Right enveloping multiplication descends to the Hecke algebra of the pair. -/
def rightEnvelopingQuotient (u : U) : Module.End ℂ ℋ :=
  descendRight D hD hfin P hP (rightEnveloping D hD hfin P hP u) fun x ↦ by
    obtain ⟨s, hs⟩ := rightEnveloping_eq_mul D hD hfin P hP u x
    exact ⟨_, hs s le_rfl⟩

omit [DecidableEq ι] in
private theorem quotient_eventually {A B : Type*} [Mul A] [Mul B]
    (φ : A → B) (hm : ∀ x y, φ (x * y) = φ x * φ y) (hφ : Function.Surjective φ)
    (G : A → A) (J : B → B) (hJ : ∀ x, J (φ x) = φ (G x))
    (r : Finset ι → A) (hG : ∀ x, ∃ s, ∀ t, s ⊆ t → G x = x * r t) (y : B) :
    ∃ s, ∀ t, s ⊆ t → J y = y * φ (r t) := by
  obtain ⟨x, rfl⟩ := hφ y
  obtain ⟨s, hs⟩ := hG x
  exact ⟨s, fun t ht ↦ (hJ x).trans ((congrArg φ (hs t ht)).trans (hm x (r t)))⟩

theorem rightCompactQuotient_eq_mul (f : C⋆) (x : ℋ) :
    ∃ s : Finset ι, ∀ t, s ⊆ t →
      rightCompactQuotient D hD hfin P hP f x =
        x * q (𝓣 (1 ⊗ₜ[ℂ] CompactHecke.rightMul D f (CompactHecke.localUnit D hD t))) :=
  quotient_eventually (A := ℋw) (B := ℋ) q (map_mul q) (quotient_surjective D hD hfin P hP)
    (rightCompact D hD hfin P hP f) (rightCompactQuotient D hD hfin P hP f) (fun _ ↦ rfl)
    (fun t ↦ 𝓣 (1 ⊗ₜ[ℂ] CompactHecke.rightMul D f (CompactHecke.localUnit D hD t)))
    (rightCompact_eq_mul D hD hfin P hP f) x

theorem rightEnvelopingQuotient_eq_mul (u : U) (x : ℋ) :
    ∃ s : Finset ι, ∀ t, s ⊆ t →
      rightEnvelopingQuotient D hD hfin P hP u x =
        x * q (𝓣 (u ⊗ₜ[ℂ] CompactHecke.localUnit D hD t)) :=
  quotient_eventually (A := ℋw) (B := ℋ) q (map_mul q) (quotient_surjective D hD hfin P hP)
    (rightEnveloping D hD hfin P hP u) (rightEnvelopingQuotient D hD hfin P hP u) (fun _ ↦ rfl)
    (fun t ↦ 𝓣 (u ⊗ₜ[ℂ] CompactHecke.localUnit D hD t))
    (rightEnveloping_eq_mul D hD hfin P hP u) x

private theorem commute_left_of_local_right {A : Type*} [Semigroup A]
    (G : A → A) (r : Finset ι → A) (h : ∀ x, ∃ s, ∀ t, s ⊆ t → G x = x * r t)
    (x y : A) : G (x * y) = x * G y := by
  obtain ⟨s, hs⟩ := h (x * y)
  obtain ⟨t, ht⟩ := h y
  exact (hs (s ∪ t) Finset.subset_union_left).trans <|
    (mul_assoc x y (r (s ∪ t))).trans (congrArg (x * ·) (ht (s ∪ t) Finset.subset_union_right).symm)

theorem rightCompactQuotient_left (f : C⋆) (x y : ℋ) :
    rightCompactQuotient D hD hfin P hP f (x * y) = x * rightCompactQuotient D hD hfin P hP f y :=
  commute_left_of_local_right _ _ (rightCompactQuotient_eq_mul D hD hfin P hP f) x y

theorem rightEnvelopingQuotient_left (u : U) (x y : ℋ) :
    rightEnvelopingQuotient D hD hfin P hP u (x * y) = x * rightEnvelopingQuotient D hD hfin P hP u y :=
  commute_left_of_local_right _ _ (rightEnvelopingQuotient_eq_mul D hD hfin P hP u) x y

theorem rightCompactQuotient_mul (f k : C⋆) (x : ℋ) :
    rightCompactQuotient D hD hfin P hP k (rightCompactQuotient D hD hfin P hP f x) =
      rightCompactQuotient D hD hfin P hP (f * k) x := by
  obtain ⟨w, rfl⟩ := quotient_surjective D hD hfin P hP x
  obtain ⟨z, rfl⟩ := ofTensor_surjective D hD hfin P hP w
  simp only [rightCompactQuotient, descendRight_quotient, rightCompact, transportRight_ofTensor]
  exact congrArg (fun v : T ↦ q (𝓣 v)) (rightCompactTensor_comp D f k z)

theorem rightCompactQuotient_pullback_mul {B : Type*} [AddCommGroup B] [Module ℂ B] [Coalgebra ℂ B]
    (r : C →ₗc[ℂ] B) (f k : WithConv (B →ₗ[ℂ] ℂ)) (x : ℋ) :
    rightCompactQuotient D hD hfin P hP (CompactHecke.pullback r k)
      (rightCompactQuotient D hD hfin P hP (CompactHecke.pullback r f) x) =
      rightCompactQuotient D hD hfin P hP (CompactHecke.pullback r (f * k)) x := by
  rw [rightCompactQuotient_mul, map_mul]

theorem rightEnvelopingQuotient_mul (u v : U) (x : ℋ) :
    rightEnvelopingQuotient D hD hfin P hP v (rightEnvelopingQuotient D hD hfin P hP u x) =
      rightEnvelopingQuotient D hD hfin P hP (u * v) x := by
  obtain ⟨w, rfl⟩ := quotient_surjective D hD hfin P hP x
  obtain ⟨z, rfl⟩ := ofTensor_surjective D hD hfin P hP w
  simp only [rightEnvelopingQuotient, descendRight_quotient, rightEnveloping, transportRight_ofTensor]
  have h := HeckeOperators.rightEnveloping_mul (C := C) (R := ℛ) ρU c
    (coefficientMap_comp D hD hfin) u v
  exact congrArg (fun G : Module.End ℂ T ↦ q (𝓣 (G z))) h.symm

/-- Multiplication by a pure compact tensor. -/
theorem quotient_mul_compact_tmul (u : U) (p r : ℛ) :
    q (𝓣 (u ⊗ₜ[ℂ] p)) * q (𝓣 (1 ⊗ₜ[ℂ] r)) = q (𝓣 (u ⊗ₜ[ℂ] (p * r))) := by
  rw [← map_mul, ← ofTensor_mul_compact]
  rfl

/-- The two right infinitesimal compact actions agree after the differential quotient. -/
theorem rightCompactQuotient_differential (Y : AlgebraicGroupLieAlgebra ℂ C) (f : C⋆) (x : ℋ) :
    rightCompactQuotient D hD hfin P hP f
      (rightEnvelopingQuotient D hD hfin P hP (UniversalEnvelopingAlgebra.ι ℂ (P.inclusion Y)) x) =
    rightCompactQuotient D hD hfin P hP (toConv (tangentFunctional C Y) * f) x := by
  let v := UniversalEnvelopingAlgebra.ι ℂ (P.inclusion Y)
  let τ := toConv (tangentFunctional C Y)
  let y := rightEnvelopingQuotient D hD hfin P hP v x
  obtain ⟨s, hs⟩ := rightEnvelopingQuotient_eq_mul D hD hfin P hP v x
  obtain ⟨t, ht⟩ := rightCompactQuotient_eq_mul D hD hfin P hP f y
  obtain ⟨r, hr⟩ := rightCompactQuotient_eq_mul D hD hfin P hP (τ * f) x
  let n := s ∪ t ∪ r
  let p := CompactHecke.localUnit D hD n
  let k := CompactHecke.rightMul D f p
  have hst : s ⊆ n := Finset.subset_union_left.trans Finset.subset_union_left
  have htt : t ⊆ n := Finset.subset_union_right.trans Finset.subset_union_left
  have hrt : r ⊆ n := Finset.subset_union_right
  have hp : (p : C⋆) * (p : C⋆) = (p : C⋆) :=
    congrArg Subtype.val (CompactHecke.localUnit_idempotent D hD n)
  have hk : p * k = k :=
    Subtype.ext ((mul_assoc (p : C⋆) (p : C⋆) f).symm.trans (congrArg (· * f) hp))
  have hτ : tangentMultiply D Y k = CompactHecke.rightMul D (τ * f) p := by
    apply Subtype.ext
    change τ * ((p : C⋆) * f) = (p : C⋆) * (τ * f)
    rw [← mul_assoc, ← CompactHecke.localUnit_comm D hD n τ, mul_assoc]
  calc
    _ = y * q (𝓣 (1 ⊗ₜ[ℂ] k)) := ht n htt
    _ = (x * q (𝓣 (v ⊗ₜ[ℂ] p))) * q (𝓣 (1 ⊗ₜ[ℂ] k)) :=
      congrArg (· * q (𝓣 (1 ⊗ₜ[ℂ] k))) (hs n hst)
    _ = x * (q (𝓣 (v ⊗ₜ[ℂ] p)) * q (𝓣 (1 ⊗ₜ[ℂ] k))) := mul_assoc _ _ _
    _ = x * q (𝓣 (v ⊗ₜ[ℂ] k)) :=
      congrArg (fun z : ℋ ↦ x * z) ((quotient_mul_compact_tmul D hD hfin P hP v p k).trans
        (congrArg (fun f₀ : ℛ ↦ q (𝓣 (v ⊗ₜ[ℂ] f₀))) hk))
    _ = x * q (𝓣 (1 ⊗ₜ[ℂ] tangentMultiply D Y k)) :=
      congrArg (x * ·) (quotient_differential D hD hfin P hP Y k)
    _ = _ := (congrArg (fun f₀ : ℛ ↦ x * q (𝓣 (1 ⊗ₜ[ℂ] f₀))) hτ).trans (hr n hrt).symm

/-- The compact differential relation is compatible with pullback of functionals. -/
theorem rightCompactQuotient_differential_pullback {B : Type*} [CommRing B] [Bialgebra ℂ B]
    (r : C →ₗc[ℂ] B) (X : AlgebraicGroupLieAlgebra ℂ C) (Y : AlgebraicGroupLieAlgebra ℂ B)
    (h : (tangentFunctional B Y).comp r.toLinearMap = tangentFunctional C X)
    (f : WithConv (B →ₗ[ℂ] ℂ)) (x : ℋ) :
    rightCompactQuotient D hD hfin P hP (CompactHecke.pullback r f)
      (rightEnvelopingQuotient D hD hfin P hP (UniversalEnvelopingAlgebra.ι ℂ (P.inclusion X)) x) =
    rightCompactQuotient D hD hfin P hP
      (CompactHecke.pullback r (toConv (tangentFunctional B Y) * f)) x := by
  have heq : CompactHecke.pullback r (toConv (tangentFunctional B Y)) = toConv (tangentFunctional C X) :=
    WithConv.ext h
  rw [map_mul, heq]
  exact rightCompactQuotient_differential D hD hfin P hP X (CompactHecke.pullback r f) x

/-- The projection from ordered tensors to the differential quotient. -/
def tensorQuotient : T →ₗ[ℂ] ℋ where
  toFun w := q (𝓣 w)
  map_smul' r x := (congrArg (fun w : ℋw ↦ q w) (map_smul 𝓣 r x)).trans (map_smul q r (𝓣 x))
  map_add' x y :=
    (congrArg (fun w : ℋw ↦ q w) (map_add 𝓣 x y)).trans (map_add q (𝓣 x) (𝓣 y))

private theorem tensorQuotient_surjective : Function.Surjective (tensorQuotient D hD hfin P hP) :=
  (quotient_surjective D hD hfin P hP).comp (ofTensor_surjective D hD hfin P hP)

local notation "π" => tensorQuotient D hD hfin P hP

private theorem rightCompactQuotient_ofTensor (f : C⋆) (z : T) :
    rightCompactQuotient D hD hfin P hP f (π z) = π (rightCompactTensor D f z) := by
  change rightCompactQuotient D hD hfin P hP f (q (𝓣 z)) = q (𝓣 (rightCompactTensor D f z))
  simp only [rightCompactQuotient, descendRight_quotient, rightCompact, transportRight_ofTensor]

private theorem rightEnvelopingQuotient_ofTensor (u : U) (z : T) :
    rightEnvelopingQuotient D hD hfin P hP u (π z) =
      π (HeckeOperators.rightEnveloping (R := ℛ) ρU c u z) := by
  change rightEnvelopingQuotient D hD hfin P hP u (q (𝓣 z)) =
    q (𝓣 (HeckeOperators.rightEnveloping (R := ℛ) ρU c u z))
  simp only [rightEnvelopingQuotient, descendRight_quotient, rightEnveloping, transportRight_ofTensor]

private theorem transfer_change_order {A B V W I : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (p : A →+ B) (hp : Function.Surjective p)
    (v₀ : V → A → A) (w₀ : W → A → A) (v₁ : V → B → B) (w₁ : W → B → B)
    (hv : ∀ u x, v₁ u (p x) = p (v₀ u x)) (hw : ∀ f x, w₁ f (p x) = p (w₀ f x))
    (u : V) (f : W) (s : Finset I) (a : I → V) (b : I → W)
    (h : ∀ x, v₀ u (w₀ f x) = ∑ i ∈ s, w₀ (b i) (v₀ (a i) x))
    (y : B) : v₁ u (w₁ f y) = ∑ i ∈ s, w₁ (b i) (v₁ (a i) y) := by
  obtain ⟨x, rfl⟩ := hp y
  simp only [hv, hw, ← map_sum, h]

/-- The adjoint coaction gives the change of order on the differential quotient. -/
theorem rightQuotient_change_order (f : C⋆) (u : U) (x : ℋ) (s : Finset (U × C))
    (hs : ρU u = ∑ i ∈ s, i.1 ⊗ₜ[ℂ] i.2) :
    rightEnvelopingQuotient D hD hfin P hP u (rightCompactQuotient D hD hfin P hP f x) =
      ∑ i ∈ s, rightCompactQuotient D hD hfin P hP (FullHecke.coefficient f i.2)
        (rightEnvelopingQuotient D hD hfin P hP i.1 x) :=
  transfer_change_order (A := T) (B := ℋ) (LinearMap.toAddMonoidHom π) (tensorQuotient_surjective D hD hfin P hP)
    (fun v z ↦ HeckeOperators.rightEnveloping (R := ℛ) ρU c v z)
    (fun k z ↦ rightCompactTensor D k z)
    (fun v y ↦ rightEnvelopingQuotient D hD hfin P hP v y)
    (fun k y ↦ rightCompactQuotient D hD hfin P hP k y)
    (rightEnvelopingQuotient_ofTensor D hD hfin P hP)
    (rightCompactQuotient_ofTensor D hD hfin P hP)
    u f s Prod.fst (fun i ↦ FullHecke.coefficient f i.2)
    (fun z ↦ rightChangeOrderTensor D hD hfin P hP f u z s hs) x

private def descendLinearFamily {A B W : Type*} [AddCommMonoid A] [Module ℂ A]
    [AddCommMonoid B] [Module ℂ B] [AddCommMonoid W] [Module ℂ W]
    (p : A →ₗ[ℂ] B) (hp : Function.Surjective p) (L : W →ₗ[ℂ] Module.End ℂ A)
    (G : W → Module.End ℂ B) (h : ∀ a x, G a (p x) = p (L a x)) :
    W →ₗ[ℂ] Module.End ℂ B where
  toFun := G
  map_add' a b := LinearMap.ext fun y ↦ by
    obtain ⟨x, rfl⟩ := hp y
    simp only [h, LinearMap.add_apply, map_add]
  map_smul' r a := LinearMap.ext fun y ↦ by
    obtain ⟨x, rfl⟩ := hp y
    simp only [h, LinearMap.smul_apply, map_smul, RingHom.id_apply]

private def rightCompactTensorLinear : C⋆ →ₗ[ℂ] Module.End ℂ T := by
  let mulRight : C⋆ →ₗ[ℂ] Module.End ℂ ℛ :=
    { toFun := CompactHecke.rightMul D
      map_add' := fun f k ↦ LinearMap.ext fun p ↦ Subtype.ext (mul_add (p : C⋆) f k)
      map_smul' := fun a f ↦ LinearMap.ext fun p ↦ Subtype.ext (mul_smul_comm a (p : C⋆) f) }
  exact (LinearMap.lTensorHom U).comp mulRight

/-- The right convolution operators are linear in the convolution functional. -/
def rightCompactQuotientLinear : C⋆ →ₗ[ℂ] Module.End ℂ ℋ :=
  descendLinearFamily π (tensorQuotient_surjective D hD hfin P hP)
    (rightCompactTensorLinear (g := g) D) (rightCompactQuotient D hD hfin P hP)
    (rightCompactQuotient_ofTensor D hD hfin P hP)

/-- The right enveloping operators are linear in the enveloping element. -/
def rightEnvelopingQuotientLinear : U →ₗ[ℂ] Module.End ℂ ℋ :=
  descendLinearFamily π (tensorQuotient_surjective D hD hfin P hP)
    (HeckeOperators.rightEnvelopingLinear (R := ℛ) ρU c) (rightEnvelopingQuotient D hD hfin P hP)
    (rightEnvelopingQuotient_ofTensor D hD hfin P hP)

theorem rightEnvelopingQuotient_one (x : ℋ) : rightEnvelopingQuotient D hD hfin P hP 1 x = x := by
  obtain ⟨z, rfl⟩ := tensorQuotient_surjective D hD hfin P hP x
  rw [rightEnvelopingQuotient_ofTensor,
    HeckeOperators.rightEnveloping_one (C := C) (R := ℛ) ρU c (coefficientMap_one D hD hfin)]
  rfl

/-- Right compact convolution acts on the compact factor of an ordered tensor. -/
theorem rightCompactQuotient_tmul (f : C⋆) (u : U) (k : ℛ) :
    rightCompactQuotient D hD hfin P hP f (π (u ⊗ₜ[ℂ] k)) =
      π (u ⊗ₜ[ℂ] CompactHecke.rightMul D f k) := by
  simpa only [rightCompactTensor, LinearMap.lTensor_tmul] using
    rightCompactQuotient_ofTensor D hD hfin P hP f (u ⊗ₜ[ℂ] k)

end Quotient

end ClassicalFPP.PairHecke
