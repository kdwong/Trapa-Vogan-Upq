import ClassicalFPP.AlgebraicCohomology
import ClassicalFPP.RationalComoduleExact

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.Representations

variable {A g : Type*} [CommRing A] [Bialgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
  {P : GKCoordinates A g} [R : P.Presentation]

local notation "Hom" => TauCeti.Comodule.Hom ℂ A

/-- A morphism of joint modules is a morphism of the underlying comodules. -/
def toComoduleHom {X Y : Representations P} {f : X.V →ₗ[ℂ] Y.V} (hf : X.Intertwines Y f) :
    letI := X.coaction
    letI := Y.coaction
    Hom X.V Y.V :=
  letI := X.coaction
  letI := Y.coaction
  ⟨f, hf.2.symm⟩

/-- A rational submodule of a joint module preserved by the Lie algebra. -/
structure StableSubmodule (X : Representations P) where
  carrier : letI := X.coaction; TauCeti.Subcomodule ℂ A X.V
  stable : letI := X.coaction; ∀ Z v, v ∈ carrier → X.action Z v ∈ carrier

/-- The kernel of a pair morphism is simultaneously stable. -/
def stableKernel {X Y : Representations P} {f : X.V →ₗ[ℂ] Y.V} (hf : X.Intertwines Y f) :
    X.StableSubmodule := by
  letI := X.coaction
  letI := Y.coaction
  refine ⟨RationalComodule.kernel (toComoduleHom hf), ?_⟩
  intro Z v hv
  change f v = 0 at hv
  change f (X.action Z v) = 0
  have h : f (X.action Z v) = Y.action Z (f v) := hf.1 Z v
  rw [h, hv, map_zero]

/-- The image of a pair morphism is simultaneously stable. -/
def stableImage {X Y : Representations P} {f : X.V →ₗ[ℂ] Y.V} (hf : X.Intertwines Y f) :
    Y.StableSubmodule := by
  letI := X.coaction
  letI := Y.coaction
  refine ⟨(toComoduleHom hf).range, ?_⟩
  intro Z v hv
  obtain ⟨x, rfl⟩ := TauCeti.Comodule.Hom.mem_range.mp hv
  exact TauCeti.Comodule.Hom.mem_range.mpr ⟨X.action Z x, hf.1 Z x⟩


section Restriction

attribute [local instance 100] LieRing.ofAssociativeRing
universe v

variable {V : Type v} [AddCommGroup V] [Module ℂ V] [TauCeti.Comodule ℂ A V]
  (act : g →ₗ⁅ℂ⁆ Module.End ℂ V) (S : TauCeti.Subcomodule ℂ A V)
  (hstable : ∀ x v, v ∈ S → act x v ∈ S)

private def restrictedAction : g →ₗ⁅ℂ⁆ Module.End ℂ S := by
  refine
    { toFun := fun Z ↦ (act Z).restrict (fun v hv ↦ hstable Z v hv)
      map_add' := ?_
      map_smul' := ?_
      map_lie' := ?_ }
  · intro Z T
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact LinearMap.congr_fun (map_add act Z T) v
  · intro c Z
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact LinearMap.congr_fun (map_smul act c Z) v
  · intro Z T
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact LinearMap.congr_fun (act.map_lie Z T) v

/-- Restrict covariant actions to a rational Lie-stable subspace on which the differential agrees. -/
def ofStableSubcomodule
    (hD : ∀ D v, v ∈ S → act (P.inclusion D) v =
      TauCeti.Comodule.coactComponent (tangentFunctional A D) v)
    (hcov : letI := P.adjoint
      letI := TauCeti.Comodule.tensor ℂ A g V
      ∃ f : Hom (g ⊗[ℂ] V) V, f.toLinearMap = TensorProduct.lift act.toLinearMap) :
    Representations.{v} P := by
  letI := P.adjoint
  let S₀ := ↥S
  letI : TauCeti.Comodule ℂ A S₀ := S.instComodule
  let i : Hom S₀ V := S.subtype
  let α := restrictedAction act S hstable
  refine ofCoaction (ModuleCat.of ℂ S₀) α (S.instComodule) ?_ ?_
  · intro D
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    have he := hD D (i v) v.property
    change act (P.inclusion D) (i v) =
      i.toLinearMap (TauCeti.Comodule.coactComponent (tangentFunctional A D) v)
    rw [he]
    simp only [TauCeti.Comodule.coactComponent_apply]
    rw [← i.map_coact_apply, LinearMap.tensorComponent_map]
    simp
  · let _ := TauCeti.Comodule.tensor ℂ A g V
    let _ := TauCeti.Comodule.tensor ℂ A g S₀
    let T := TauCeti.Comodule.Hom.tensorMap (TauCeti.Comodule.Hom.id ℂ A g) i
    obtain ⟨F, hF⟩ := hcov
    let E := TensorProduct.lift α.toLinearMap
    have hE : i.toLinearMap.comp E = F.toLinearMap.comp T.toLinearMap := by
      ext Z v
      change ↑(α Z v) = F.toLinearMap (Z ⊗ₜ[ℂ] i v)
      rw [hF, TensorProduct.lift.tmul]
      rfl
    refine ⟨⟨E, ?_⟩, rfl⟩
    apply LinearMap.ext
    intro t
    have hi₀ : Function.Injective i.toLinearMap := by
      intro x y h
      exact Subtype.ext h
    have hi : Function.Injective (i.toLinearMap.rTensor A) :=
      Module.Flat.rTensor_preserves_injective_linearMap i.toLinearMap hi₀
    apply hi
    let d1 : (g ⊗[ℂ] S₀) →ₗ[ℂ] (g ⊗[ℂ] S₀) ⊗[ℂ] A := TauCeti.Comodule.coact
    let d2 : (g ⊗[ℂ] V) →ₗ[ℂ] (g ⊗[ℂ] V) ⊗[ℂ] A := TauCeti.Comodule.coact
    let dS : S₀ →ₗ[ℂ] S₀ ⊗[ℂ] A := TauCeti.Comodule.coact
    let dX : V →ₗ[ℂ] V ⊗[ℂ] A := TauCeti.Comodule.coact
    change i.toLinearMap.rTensor A (E.rTensor A (d1 t)) = i.toLinearMap.rTensor A (dS (E t))
    rw [← LinearMap.rTensor_comp_apply, hE, LinearMap.rTensor_comp_apply]
    have ht : T.toLinearMap.rTensor A (d1 t) = d2 (T t) := T.map_coact_apply t
    have hf : F.toLinearMap.rTensor A (d2 (T t)) = dX (F (T t)) := F.map_coact_apply (T t)
    have he : F (T t) = i (E t) := (LinearMap.congr_fun hE t).symm
    have hι : i.toLinearMap.rTensor A (dS (E t)) = dX (i (E t)) := i.map_coact_apply (E t)
    rw [ht, hf, he, hι]


end Restriction

namespace StableSubmodule

variable {X : Representations P} (S : X.StableSubmodule)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A simultaneously stable subspace inherits the two compatible actions. -/
def asGK : Representations P :=
  letI := X.coaction
  ofStableSubcomodule X.action S.carrier S.stable
    (fun D v _ ↦ LinearMap.congr_fun (X.differential D) v) X.covariance

private abbrev quotientSpace :=
  letI := X.coaction
  X.V ⧸ S.carrier.carrier

private def quotientAction : g →ₗ⁅ℂ⁆ Module.End ℂ S.quotientSpace := by
  letI := X.coaction
  let N := S.carrier.carrier
  let q := N.mkQ
  let action (Z : g) : Module.End ℂ S.quotientSpace :=
    N.liftQ (q.comp (X.action Z)) (by
      intro v hv
      exact LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero N).mpr (S.stable Z v hv)))
  have hq (Z : g) (v : X.V) : action Z (q v) = q (X.action Z v) := rfl
  refine
    { toFun := action
      map_add' := ?_
      map_smul' := ?_
      map_lie' := ?_ }
  · intro Z T
    apply LinearMap.ext
    intro v
    obtain ⟨v, rfl⟩ := N.mkQ_surjective v
    change action (Z + T) (q v) = action Z (q v) + action T (q v)
    simp only [hq, map_add, LinearMap.add_apply]
  · intro c Z
    apply LinearMap.ext
    intro v
    obtain ⟨v, rfl⟩ := N.mkQ_surjective v
    change action (c • Z) (q v) = c • action Z (q v)
    simp only [hq, map_smul, LinearMap.smul_apply]
  · intro Z T
    apply LinearMap.ext
    intro v
    obtain ⟨v, rfl⟩ := N.mkQ_surjective v
    change action ⁅Z, T⁆ (q v) =
      action Z (action T (q v)) - action T (action Z (q v))
    simp only [hq, X.action.map_lie, Ring.lie_def, LinearMap.sub_apply,
      Module.End.mul_apply, map_sub]

/-- The quotient by a simultaneously stable subspace is an algebraic joint module. -/
def quotientGK : Representations P := by
  letI := X.coaction
  letI := P.adjoint
  let Q := S.quotientSpace
  letI : TauCeti.Comodule ℂ A Q := RationalComodule.quotient S.carrier
  let q : Hom X.V Q := RationalComodule.quotientMap S.carrier
  let α := S.quotientAction
  have hq (Z : g) (v : X.V) : α Z (q v) = q (X.action Z v) := rfl
  have hsurj : Function.Surjective q := S.carrier.carrier.mkQ_surjective
  refine ofCoaction (ModuleCat.of ℂ Q) α (RationalComodule.quotient S.carrier) ?_ ?_
  · intro D
    apply LinearMap.ext
    intro v
    obtain ⟨v, rfl⟩ := hsurj v
    change α (P.inclusion D) (q v) =
      TauCeti.Comodule.coactComponent (tangentFunctional A D) (q v)
    rw [hq, X.differential D]
    simp only [TauCeti.Comodule.coactComponent_apply]
    rw [← q.map_coact_apply, LinearMap.tensorComponent_map]
    simp
  · let _ := TauCeti.Comodule.tensor ℂ A g X.V
    let _ := TauCeti.Comodule.tensor ℂ A g Q
    let T := TauCeti.Comodule.Hom.tensorMap (TauCeti.Comodule.Hom.id ℂ A g) q
    obtain ⟨F, hF⟩ := X.covariance
    let E := TensorProduct.lift α.toLinearMap
    have hE : E.comp T.toLinearMap = q.toLinearMap.comp F.toLinearMap := by
      refine TensorProduct.ext' fun Z v ↦ ?_
      change E (Z ⊗ₜ[ℂ] q v) = q (F.toLinearMap (Z ⊗ₜ[ℂ] v))
      rw [hF, TensorProduct.lift.tmul]
      exact hq Z v
    refine ⟨⟨E, ?_⟩, rfl⟩
    have hT : Function.Surjective T := LinearMap.lTensor_surjective g (g := q.toLinearMap) hsurj
    apply LinearMap.ext
    intro t
    obtain ⟨t, rfl⟩ := hT t
    let d1 : (g ⊗[ℂ] X.V) →ₗ[ℂ] (g ⊗[ℂ] X.V) ⊗[ℂ] A := TauCeti.Comodule.coact
    let d2 : (g ⊗[ℂ] Q) →ₗ[ℂ] (g ⊗[ℂ] Q) ⊗[ℂ] A := TauCeti.Comodule.coact
    let dQ : Q →ₗ[ℂ] Q ⊗[ℂ] A := TauCeti.Comodule.coact
    let dX := X.coact
    change E.rTensor A (d2 (T t)) = dQ (E (T t))
    have ht : T.toLinearMap.rTensor A (d1 t) = d2 (T t) := T.map_coact_apply t
    have hf : F.toLinearMap.rTensor A (d1 t) = dX (F t) := F.map_coact_apply t
    have he : E (T t) = q (F t) := LinearMap.congr_fun hE t
    have hq' : q.toLinearMap.rTensor A (dX (F t)) = dQ (q (F t)) := q.map_coact_apply (F t)
    rw [← ht, ← LinearMap.rTensor_comp_apply, hE, LinearMap.rTensor_comp_apply, hf, he, hq']


theorem coaction_asGK :
    letI := X.coaction
    S.asGK.coaction = S.carrier.instComodule := by
  letI := X.coaction
  exact R.action_injective (action_coaction S.asGK)

theorem coaction_quotientGK :
    letI := X.coaction
    S.quotientGK.coaction = RationalComodule.quotient S.carrier := by
  letI := X.coaction
  exact R.action_injective (action_coaction S.quotientGK)

/-- The inclusion of an algebraic pair submodule. -/
def inclusion : S.asGK.V →ₗ[ℂ] X.V :=
  letI := X.coaction
  S.carrier.subtype.toLinearMap

theorem inclusion_intertwines : S.asGK.Intertwines X S.inclusion := by
  let _ := X.coaction
  refine ⟨fun _ _ ↦ rfl, ?_⟩
  unfold coact
  rw [S.coaction_asGK]
  exact S.carrier.subtype.map_coact.symm

/-- The projection to an algebraic pair quotient. -/
def projection : X.V →ₗ[ℂ] S.quotientGK.V :=
  letI := X.coaction
  S.carrier.carrier.mkQ

theorem projection_intertwines : X.Intertwines S.quotientGK S.projection := by
  let _ := X.coaction
  let _ := RationalComodule.quotient S.carrier
  refine ⟨fun _ _ ↦ rfl, ?_⟩
  unfold coact
  rw [S.coaction_quotientGK]
  exact (RationalComodule.quotientMap S.carrier).map_coact.symm

end StableSubmodule

end ClassicalFPP.Representations
