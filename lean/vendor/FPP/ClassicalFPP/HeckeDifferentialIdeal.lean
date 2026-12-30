import ClassicalFPP.HeckeTensorOrder
import ClassicalFPP.WeakHeckeCoaction
import ClassicalFPP.RationalPointSeparation

noncomputable section

set_option maxHeartbeats 1300000

open WithConv TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped TensorProduct DirectSum RingTheory.LinearMap

namespace ClassicalFPP.PairHecke

variable {C ι g : Type*} [CommRing C] [HopfAlgebra ℂ C] [DecidableEq ι]
  [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (P : GKCoordinates C g) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "iU" => UniversalEnvelopingAlgebra.ι ℂ
local notation "ℛ" => (CompactHecke.algebra D : Type _)
local notation "C⋆" => WithConv (C →ₗ[ℂ] ℂ)
local notation "T" => U ⊗[ℂ] ℛ
local notation "Tfull" => U ⊗[ℂ] C⋆
local notation "LieK" => AlgebraicGroupLieAlgebra ℂ C
local notation "W" => (weakAlgebra D hD hfin P hP : Type _)
local notation "Θ" => ofTensor D hD hfin P hP
local notation "E" => tensorEquiv D hD hfin P hP
local notation "e" => weakTensorInFull (g := g) D
local notation "ρ" => EnvelopingCoaction.algebraMap P.adjoint hP
local notation "m" => FullHecke.product (ρ)
local notation "weakProduct" => HeckeOperators.tensorOperator (C := C) (R := ℛ) ρ
  (coefficientMap D hD hfin)
local notation "CT" => weakTensorCoaction D hD hfin P hP

private abbrev fullDifference (Y : LieK) : Tfull :=
  iU (P.inclusion Y) ⊗ₜ[ℂ] (1 : C⋆) - (1 : U) ⊗ₜ[ℂ] toConv (tangentFunctional C Y)

local notation "diff" => fullDifference P

private theorem fullProduct_assoc (x y z : Tfull) : m (m x y) z = m x (m y z) :=
  FullHecke.product_assoc ρ (fun u ↦ by
    let _ := EnvelopingCoaction.comodule P.adjoint hP
    exact coassoc_apply u) x y z

private def fullDifferentialSpan : Submodule ℂ Tfull :=
  Submodule.span ℂ (Set.range fun p : LieK × T ↦ m (diff p.1) (e p.2))

local notation "S" => fullDifferentialSpan D P hP

private theorem fullDifferentialSpan_stable (A : Tfull →ₗ[ℂ] Tfull)
    (hA : ∀ (Y : LieK) z, A (m (diff Y) (e z)) ∈ S) {x : Tfull} (hx : x ∈ S) :
    A x ∈ S :=
  (show S ≤ (S).comap A from Submodule.span_le.mpr (by
    rintro _ ⟨⟨Y, z⟩, rfl⟩
    exact hA Y z)) hx

include hD hfin in
private theorem fullDifferentialSpan_mul_right {x : Tfull} (hx : x ∈ S) (y : T) :
    m x (e y) ∈ S := by
  apply fullDifferentialSpan_stable D P hP ((m).flip (e y)) ?_ hx
  intro Y z
  change m (m (diff Y) (e z)) (e y) ∈ S
  rw [fullProduct_assoc P hP, ← weakTensorInFull_mul D hD hfin P hP]
  exact Submodule.subset_span ⟨(Y, weakProduct z y), rfl⟩

private theorem fullDifferentialSpan_mul_enveloping
    (hder : letI := P.adjoint
      ∀ (Y : LieK) (x : g), coactComponent (tangentFunctional C Y) x = ⁅P.inclusion Y, x⁆)
    (u : U) {x : Tfull} (hx : x ∈ S) : m (u ⊗ₜ[ℂ] (1 : C⋆)) x ∈ S := by
  have h (z : T) : m (u ⊗ₜ[ℂ] (1 : C⋆)) (e z) =
      e (HeckeOperators.leftEnveloping (R := ℛ) u z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul v f =>
      rw [HeckeOperators.leftEnveloping_tmul]
      exact FullHecke.product_left_enveloping_tmul P hP u v (f : C⋆)
  apply fullDifferentialSpan_stable D P hP (m (u ⊗ₜ[ℂ] (1 : C⋆))) ?_ hx
  intro Y z
  rw [← fullProduct_assoc P hP, ← FullHecke.differentialDefect_commutes_enveloping P hP Y (hder Y) u,
    fullProduct_assoc P hP, h]
  exact Submodule.subset_span ⟨(Y, HeckeOperators.leftEnveloping (R := ℛ) u z), rfl⟩

include hD hfin in
private theorem fullDifferentialSpan_mul_point
    (hconj : ∀ (p : WithConv (C →ₐ[ℂ] ℂ)) (Y : LieK),
      atPoint p.ofConv P.adjoint (P.inclusion Y) = P.inclusion (conjugateTangent p Y))
    (p : C →ₐ[ℂ] ℂ) {x : Tfull} (hx : x ∈ S) :
    m ((1 : U) ⊗ₜ[ℂ] toConv p.toLinearMap) x ∈ S := by
  apply fullDifferentialSpan_stable D P hP (m ((1 : U) ⊗ₜ[ℂ] toConv p.toLinearMap)) ?_ hx
  intro Y z
  rw [← fullProduct_assoc P hP,
    FullHecke.differentialDefect_covariant_atPoint_of_inclusion P hP (toConv p) Y (hconj (toConv p) Y),
    fullProduct_assoc P hP, ← weakTensorInFull_atPoint D hD hfin P hP]
  exact Submodule.subset_span ⟨(conjugateTangent (toConv p) Y, atPoint p (CT) z), rfl⟩

variable (hC : AlgebraicPointsSeparate C)
  (hder : letI := P.adjoint
    ∀ (Y : AlgebraicGroupLieAlgebra ℂ C) (x : g),
      coactComponent (tangentFunctional C Y) x = ⁅P.inclusion Y, x⁆)
  (hconj : ∀ (p : WithConv (C →ₐ[ℂ] ℂ)) (Y : AlgebraicGroupLieAlgebra ℂ C),
    atPoint p.ofConv P.adjoint (P.inclusion Y) = P.inclusion (conjugateTangent p Y))

include hD hfin hC hconj in
private theorem fullDifferentialSpan_mul_compact (f : ℛ) (z : T) (hz : e z ∈ S) :
    m ((1 : U) ⊗ₜ[ℂ] (f : C⋆)) (e z) ∈ S := by
  let N : Submodule ℂ T := (S).comap e
  let _ := CT
  let A := subcomoduleOfAlgebraicPoints hC (CT) N (by
    intro p y hy
    change e (atPoint p (CT) y) ∈ S
    rw [weakTensorInFull_atPoint D hD hfin P hP]
    exact fullDifferentialSpan_mul_point D hD hfin P hP hconj p hy)
  have hz' : z ∈ A := hz
  have h := A.rid_lTensor_coact_mem (f : C⋆).ofConv hz'
  change e (LinearMap.tensorComponent (f : C⋆).ofConv ((CT).coact z)) ∈ S at h
  rw [← weakTensor_leftConvolution D hD hfin P hP, weakTensorInFull_mul D hD hfin P hP] at h
  exact h

include hD hfin hC hder hconj in
private theorem fullDifferentialSpan_mul_left (a z : T) (hz : e z ∈ S) :
    m (e a) (e z) ∈ S := by
  induction a using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]; exact (S).zero_mem
  | add x y hx hy => simpa only [map_add, LinearMap.add_apply] using (S).add_mem hx hy
  | tmul u f =>
    have he : e (u ⊗ₜ[ℂ] f) =
        m (u ⊗ₜ[ℂ] (1 : C⋆)) ((1 : U) ⊗ₜ[ℂ] (f : C⋆)) := by
      rw [FullHecke.product_left_enveloping_tmul P hP, mul_one]
      rfl
    rw [he, fullProduct_assoc P hP]
    exact fullDifferentialSpan_mul_enveloping D P hP hder u
      (fullDifferentialSpan_mul_compact D hD hfin P hP hC hconj f z hz)

private abbrev weakAlgebraInFull : W →ₗ[ℂ] Tfull := (e).comp (E).symm.toLinearMap
local notation "J" => weakAlgebraInFull D hD hfin P hP

private theorem weakAlgebraInFull_ofTensor (z : T) : J (Θ z) = e z :=
  congrArg e ((E).symm_apply_apply z)

private theorem weakAlgebraInFull_mul (x y : W) : J (x * y) = m (J x) (J y) := by
  obtain ⟨a, rfl⟩ := ofTensor_surjective D hD hfin P hP x
  obtain ⟨b, rfl⟩ := ofTensor_surjective D hD hfin P hP y
  rw [← ofTensor_mul, weakAlgebraInFull_ofTensor, weakAlgebraInFull_ofTensor, weakAlgebraInFull_ofTensor]
  exact weakTensorInFull_mul D hD hfin P hP a b

private theorem weakAlgebraInFull_differentialRelation (Y : LieK) (f : ℛ) :
    J (differentialRelation D hD hfin P hP Y f) = m (diff Y) (e ((1 : U) ⊗ₜ[ℂ] f)) := by
  rw [differentialRelation, map_sub, weakAlgebraInFull_ofTensor, weakAlgebraInFull_ofTensor]
  change iU (P.inclusion Y) ⊗ₜ[ℂ] (f : C⋆) -
      (1 : U) ⊗ₜ[ℂ] (toConv (tangentFunctional C Y) * (f : C⋆)) =
    m (diff Y) ((1 : U) ⊗ₜ[ℂ] (f : C⋆))
  rw [fullDifference, map_sub, LinearMap.sub_apply, FullHecke.product_left_enveloping_tmul P hP, mul_one,
    FullHecke.product_right_compact, LinearMap.lTensor_tmul, LinearMap.flip_apply, LinearMap.mul_apply']

/-- The linear span of the right multiples of the compact differential relations. -/
def differentialRightMultiples : Submodule ℂ W :=
  Submodule.span ℂ (Set.range fun p : (LieK × ℛ) × W ↦
    differentialRelation D hD hfin P hP p.1.1 p.1.2 * p.2)

local notation "Sright" => differentialRightMultiples D hD hfin P hP

set_option maxHeartbeats 880000 in
private theorem fullDifferentialSpan_eq_map : S = (Sright).map (J) := by
  rw [differentialRightMultiples, Submodule.map_span]
  apply congrArg (Submodule.span ℂ : Set Tfull → Submodule ℂ Tfull)
  ext z
  constructor
  · rintro ⟨⟨Y, a⟩, rfl⟩
    obtain ⟨s, hs⟩ := exists_weak_left_localUnit D hD hfin P hP (Θ a)
    let l := CompactHecke.localUnit D hD s
    have he : Θ ((1 : U) ⊗ₜ[ℂ] l) * Θ a = Θ a := hs s le_rfl
    refine ⟨differentialRelation D hD hfin P hP Y l * Θ a, ⟨((Y, l), Θ a), rfl⟩, ?_⟩
    rw [weakAlgebraInFull_mul, weakAlgebraInFull_differentialRelation, fullProduct_assoc P hP,
      ← weakAlgebraInFull_ofTensor D hD hfin P hP ((1 : U) ⊗ₜ[ℂ] l),
      ← weakAlgebraInFull_mul, he, weakAlgebraInFull_ofTensor]
  · rintro ⟨_, ⟨⟨⟨Y, f⟩, x⟩, rfl⟩, rfl⟩
    obtain ⟨a, rfl⟩ := ofTensor_surjective D hD hfin P hP x
    refine ⟨(Y, weakProduct ((1 : U) ⊗ₜ[ℂ] f) a), ?_⟩
    change m (diff Y) (e (weakProduct ((1 : U) ⊗ₜ[ℂ] f) a)) =
      J (differentialRelation D hD hfin P hP Y f * Θ a)
    rw [weakTensorInFull_mul D hD hfin P hP, ← fullProduct_assoc P hP,
      ← weakAlgebraInFull_differentialRelation, ← weakAlgebraInFull_ofTensor D hD hfin P hP a,
      weakAlgebraInFull_mul]

include hC hder hconj in
set_option maxHeartbeats 1150000 in
/-- Every element of the two-sided differential ideal is a linear combination
of right multiples of the differential relations. -/
theorem differentialIdeal_mem_iff_mem_rightMultiples (x : W) :
    x ∈ differentialIdeal D hD hfin P hP ↔ x ∈ Sright := by
  let N : Submodule ℂ W := (S).comap (J)
  let I := TwoSidedIdeal.mk' (N : Set W) N.zero_mem (fun hx hy ↦ N.add_mem hx hy)
    (fun hx ↦ N.neg_mem hx)
    (fun {a b} hb ↦ by
      obtain ⟨a, rfl⟩ := ofTensor_surjective D hD hfin P hP a
      obtain ⟨b, rfl⟩ := ofTensor_surjective D hD hfin P hP b
      change J (Θ b) ∈ S at hb
      change J (Θ a * Θ b) ∈ S
      rw [weakAlgebraInFull_ofTensor] at hb
      rw [weakAlgebraInFull_mul, weakAlgebraInFull_ofTensor, weakAlgebraInFull_ofTensor]
      exact fullDifferentialSpan_mul_left D hD hfin P hP hC hder hconj a b hb)
    (fun {a b} ha ↦ by
      obtain ⟨b, rfl⟩ := ofTensor_surjective D hD hfin P hP b
      change J (a * Θ b) ∈ S
      rw [weakAlgebraInFull_mul, weakAlgebraInFull_ofTensor]
      exact fullDifferentialSpan_mul_right D hD hfin P hP ha b)
  have hmem (y : W) : y ∈ I ↔ J y ∈ S :=
    TwoSidedIdeal.mem_mk' (N : Set W) _ _ _ _ _ y
  have hI : differentialIdeal D hD hfin P hP ≤ I := TwoSidedIdeal.span_le.mpr (by
    rintro _ ⟨⟨Y, f⟩, rfl⟩
    apply (hmem _).2
    rw [weakAlgebraInFull_differentialRelation]
    exact Submodule.subset_span ⟨(Y, (1 : U) ⊗ₜ[ℂ] f), rfl⟩)
  constructor
  · intro hx
    have hm := (hmem x).1 (hI hx)
    rw [fullDifferentialSpan_eq_map D hD hfin P hP] at hm
    obtain ⟨y, hy, hxy⟩ := Submodule.mem_map.mp hm
    exact ((weakTensorInFull_injective (g := g) D).comp (E).symm.injective hxy) ▸ hy
  · intro hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨⟨⟨Y, f⟩, z⟩, rfl⟩
      exact (differentialIdeal D hD hfin P hP).mul_mem_right _ _
        (TwoSidedIdeal.subset_span ⟨(Y, f), rfl⟩)
    · exact (differentialIdeal D hD hfin P hP).zero_mem
    · intro a b _ _ ha hb
      exact (differentialIdeal D hD hfin P hP).add_mem ha hb
    · intro c a _ ha
      exact ideal_smul_mem D hD hfin P hP (differentialIdeal D hD hfin P hP) c a ha

private abbrev rightOrder : T ≃ₗ[ℂ] T :=
  HeckeOperators.tensorOrderEquiv (C := C) (V := U) («E» := ℛ)
    (EnvelopingCoaction.comodule P.adjoint hP) (coefficientMap D hD hfin)
    (coefficientMap_comp D hD hfin) (coefficientMap_one D hD hfin)

local notation "O" => rightOrder D hD hfin P hP

private theorem weakAlgebraInFull_rightEnveloping (u : U) (a : W) :
    J (rightEnveloping D hD hfin P hP u a) = m (J a) (u ⊗ₜ[ℂ] (1 : C⋆)) := by
  obtain ⟨z, rfl⟩ := ofTensor_surjective D hD hfin P hP a
  change J (Θ (HeckeOperators.rightEnveloping (R := ℛ) ρ (coefficientMap D hD hfin)
    u ((E).symm ((E) z)))) = m (J (Θ z)) (u ⊗ₜ[ℂ] (1 : C⋆))
  rw [LinearEquiv.symm_apply_apply, weakAlgebraInFull_ofTensor, weakAlgebraInFull_ofTensor,
    FullHecke.product_right_enveloping]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v f =>
    simp only [weakTensorInFull, LinearMap.lTensor_tmul, HeckeOperators.rightEnveloping_tmul]
    generalize ρ u = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul w c => rfl

private theorem full_rightOrder_tmul (u : U) (f : ℛ) :
    e (O (u ⊗ₜ[ℂ] f)) = m (e ((1 : U) ⊗ₜ[ℂ] f)) (u ⊗ₜ[ℂ] (1 : C⋆)) := by
  rw [HeckeOperators.tensorOrderEquiv_tmul, FullHecke.product_right_enveloping]
  change e (TensorProduct.map LinearMap.id (coefficientMap D hD hfin f) (ρ u)) =
    HeckeOperators.rightEnveloping (R := C⋆) ρ FullHecke.coefficient u ((1 : U) ⊗ₜ[ℂ] (f : C⋆))
  rw [HeckeOperators.rightEnveloping_tmul,
    show LinearMap.mul ℂ U 1 = LinearMap.id from LinearMap.ext one_mul]
  generalize ρ u = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v c => rfl

/-- The linear span of the right enveloping multiples of the compact differential relations. -/
def differentialEnvelopingMultiples : Submodule ℂ W :=
  Submodule.span ℂ (Set.range fun p : (LieK × ℛ) × U ↦
    rightEnveloping D hD hfin P hP p.2 (differentialRelation D hD hfin P hP p.1.1 p.1.2))

local notation "Senv" => differentialEnvelopingMultiples D hD hfin P hP

private theorem differential_rightOrder_tmul (Y : LieK) (u : U) (f : ℛ) :
    J (rightEnveloping D hD hfin P hP u (differentialRelation D hD hfin P hP Y f)) =
      m (diff Y) (e (O (u ⊗ₜ[ℂ] f))) := by
  rw [weakAlgebraInFull_rightEnveloping, weakAlgebraInFull_differentialRelation,
    fullProduct_assoc P hP, full_rightOrder_tmul]

private theorem fullDifferentialSpan_eq_enveloping_map : S = (Senv).map J := by
  rw [differentialEnvelopingMultiples, Submodule.map_span]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨Y, z⟩, rfl⟩
    obtain ⟨w, rfl⟩ := (O).surjective z
    change _ ∈ Submodule.span ℂ _
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simpa only [map_add, LinearEquiv.map_add] using Submodule.add_mem _ hx hy
    | tmul u f =>
      exact Submodule.subset_span ⟨_, ⟨((Y, f), u), rfl⟩,
        differential_rightOrder_tmul D hD hfin P hP Y u f⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨⟨⟨Y, f⟩, u⟩, rfl⟩, rfl⟩
    rw [differential_rightOrder_tmul]
    exact Submodule.subset_span ⟨(Y, O (u ⊗ₜ[ℂ] f)), rfl⟩

include hC hder hconj in
/-- The differential ideal is generated, as a linear space, by right enveloping
multiples of the compact differential relations. -/
theorem differentialIdeal_mem_iff_mem_envelopingMultiples (x : W) :
    x ∈ differentialIdeal D hD hfin P hP ↔ x ∈ Senv := by
  rw [differentialIdeal_mem_iff_mem_rightMultiples D hD hfin P hP hC hder hconj]
  have hJ : Function.Injective J := (weakTensorInFull_injective (g := g) D).comp (E).symm.injective
  rw [Submodule.map_injective_of_injective hJ
    ((fullDifferentialSpan_eq_map D hD hfin P hP).symm.trans
      (fullDifferentialSpan_eq_enveloping_map D hD hfin P hP))]


end ClassicalFPP.PairHecke
