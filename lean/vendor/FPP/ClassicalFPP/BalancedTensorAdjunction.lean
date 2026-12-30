import ClassicalFPP.BalancedTensor

noncomputable section

open scoped TensorProduct

namespace ClassicalFPP.BalancedTensor

variable {A R M N W : Type*}
  [NonUnitalRing A] [Module ℂ A] [NonUnitalRing R] [Module ℂ R]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [AddCommGroup W] [Module ℂ W]

/-- The vector space of linear maps intertwining two actions. -/
def intertwiners {S X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (a : S → Module.End ℂ X) (b : S → Module.End ℂ Y) : Submodule ℂ (X →ₗ[ℂ] Y) where
  carrier := { f | ∀ s x, f (a s x) = b s (f x) }
  zero_mem' := fun _ _ ↦ (map_zero _).symm
  add_mem' hf hg := fun s x ↦ by simp only [LinearMap.add_apply, map_add, hf s x, hg s x]
  smul_mem' k _ hf := fun s x ↦ by simp only [LinearMap.smul_apply, map_smul, hf s x]

variable (right : R →ₗ[ℂ] Module.End ℂ M) (left : R →ₗ[ℂ] Module.End ℂ N)
  (a : A →ₙₐ[ℂ] Module.End ℂ M) (b : A →ₙₐ[ℂ] Module.End ℂ W)
  (ha : ∀ x r m, a x (right r m) = right r (a x m))
  (hr : ∀ r s m, right (r * s) m = right s (right r m))

private def homEnd (r : R) : Module.End ℂ (intertwiners a b) where
  toFun f := ⟨f.1.comp (right r), fun x m ↦
    (congrArg f.1 (ha x r m).symm).trans (f.2 x (right r m))⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)

/-- The smaller algebra acts on the intertwiner space through right multiplication on the first factor. -/
def homAction : R →ₙₐ[ℂ] Module.End ℂ (intertwiners a b) where
  toFun := homEnd right a b ha
  map_zero' := LinearMap.ext fun f ↦ Subtype.ext (LinearMap.ext fun m ↦ by
    change f.1 (right 0 m) = 0
    simp only [map_zero, LinearMap.zero_apply])
  map_add' r s := LinearMap.ext fun f ↦ Subtype.ext (LinearMap.ext fun m ↦ by
    change f.1 (right (r + s) m) = f.1 (right r m) + f.1 (right s m)
    simp only [map_add, LinearMap.add_apply])
  map_smul' k r := LinearMap.ext fun f ↦ Subtype.ext (LinearMap.ext fun m ↦ by
    change f.1 (right (k • r) m) = k • f.1 (right r m)
    simp only [map_smul, LinearMap.smul_apply])
  map_mul' r s := LinearMap.ext fun f ↦ Subtype.ext (LinearMap.ext fun m ↦
    congrArg f.1 (hr r s m))

@[simp] theorem homAction_apply (r : R) (f : intertwiners a b) (m : M) :
    (homAction right a b ha hr r f).1 m = f.1 (right r m) := rfl

local notation "Fwd" => intertwiners (leftAction right left a ha) b
local notation "Rev" => intertwiners left (homAction right a b ha hr)

private def curryMap (f : Fwd) : Rev := by
  let F := (TensorProduct.curry (f.1.comp (relations right left).mkQ)).flip
  have hF (n : N) : F n ∈ intertwiners a b := fun x m ↦ f.2 x (mk right left m n)
  refine ⟨F.codRestrict (intertwiners a b) hF, fun r n ↦ ?_⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro m
  exact congrArg f.1 (mk_balance right left m r n).symm

private def uncurryMap (g : Rev) : Fwd := by
  let G := ((intertwiners a b).subtype.comp g.1).flip
  have hG (m : M) (r : R) (n : N) : G (right r m) n = G m (left r n) :=
    (congrArg (fun f : intertwiners a b ↦ f.1 m) (g.2 r n)).symm
  let F := lift right left G hG
  refine ⟨F, fun x z ↦ ?_⟩
  have h : F.comp (leftAction right left a ha x) = (b x).comp F := by
    apply hom_ext
    intro m n
    exact (g.1 n).2 x m
  exact LinearMap.congr_fun h z

/-- Tensor–Hom adjunction for the balanced product over a nonunital algebra. -/
def tensorHomEquiv : Fwd ≃ₗ[ℂ] Rev where
  toFun := curryMap right left a b ha hr
  invFun := uncurryMap right left a b ha hr
  left_inv _ := Subtype.ext (hom_ext right left fun _ _ ↦ rfl)
  right_inv _ := Subtype.ext (LinearMap.ext fun _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl))
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl))
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl))

theorem tensorHomEquiv_apply (f : Fwd) (m : M) (n : N) :
    (((tensorHomEquiv right left a b ha hr f).1 n).1 m) = f.1 (mk right left m n) := rfl

section LocalVectors

variable {I X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  (act : R →ₙₐ[ℂ] Module.End ℂ X) (e : Finset I → R)

/-- The subspace of vectors fixed by all sufficiently large local identities. -/
def localVectors : Submodule ℂ X where
  carrier := {v | ∃ s, ∀ t, s ⊆ t → act (e t) v = v}
  zero_mem' := ⟨∅, fun _ _ ↦ map_zero _⟩
  add_mem' := by
    classical
    rintro x y ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨s ∪ t, fun u hu ↦ by
      simp only [map_add, hs u (Finset.subset_union_left.trans hu),
        ht u (Finset.subset_union_right.trans hu)]⟩
  smul_mem' k _ hx := by
    obtain ⟨s, hs⟩ := hx
    exact ⟨s, fun t ht ↦ by rw [map_smul, hs t ht]⟩

variable (he : ∀ r, ∃ s, ∀ t, s ⊆ t → e t * r = r)

include he in
private theorem act_mem_localVectors (r : R) (v : X) : act r v ∈ localVectors act e := by
  obtain ⟨s, hs⟩ := he r
  refine ⟨s, fun t ht ↦ ?_⟩
  exact (LinearMap.congr_fun (map_mul act (e t) r) v).symm.trans
    (congrArg (fun p ↦ act p v) (hs t ht))

/-- The original action restricts to the vectors fixed by local identities. -/
def localAction : R →ₙₐ[ℂ] Module.End ℂ (localVectors act e) where
  toFun r :=
    { toFun := fun v ↦ ⟨act r v.1, act_mem_localVectors act e he r v.1⟩
      map_add' v w := Subtype.ext ((act r).map_add v.1 w.1)
      map_smul' k v := Subtype.ext ((act r).map_smul k v.1) }
  map_zero' := LinearMap.ext fun v ↦ Subtype.ext (LinearMap.congr_fun (map_zero act) v.1)
  map_add' r s := LinearMap.ext fun v ↦ Subtype.ext (LinearMap.congr_fun (map_add act r s) v.1)
  map_smul' k r := LinearMap.ext fun v ↦ Subtype.ext (LinearMap.congr_fun (map_smul act k r) v.1)
  map_mul' r s := LinearMap.ext fun v ↦ Subtype.ext (LinearMap.congr_fun (map_mul act r s) v.1)

/-- Every vector in the local part is fixed by sufficiently large local identities in the restricted action. -/
theorem localAction_localUnit (v : localVectors act e) :
    ∃ s, ∀ t, s ⊆ t → localAction act e he (e t) v = v := by
  obtain ⟨s, hs⟩ := v.2
  exact ⟨s, fun t ht ↦ Subtype.ext (hs t ht)⟩

variable (source : R → Module.End ℂ Y)
  (hsource : ∀ y, ∃ s, ∀ t, s ⊆ t → source (e t) y = y)

include hsource in
private theorem map_mem_localVectors (f : intertwiners source act) (y : Y) :
    f.1 y ∈ localVectors act e := by
  obtain ⟨s, hs⟩ := hsource y
  exact ⟨s, fun t ht ↦ (f.2 (e t) y).symm.trans (congrArg f.1 (hs t ht))⟩

/-- A map from a locally unital source has image in the locally unital part of the target. -/
def localHomEquiv :
    intertwiners source act ≃ₗ[ℂ] intertwiners source (localAction act e he) where
  toFun f := ⟨f.1.codRestrict (localVectors act e) (map_mem_localVectors act e source hsource f),
    fun r y ↦ Subtype.ext (f.2 r y)⟩
  invFun g := ⟨(localVectors act e).subtype.comp g.1,
    fun r y ↦ congrArg Subtype.val (g.2 r y)⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (LinearMap.ext fun _ ↦ Subtype.ext rfl)
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ Subtype.ext rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ Subtype.ext rfl)

theorem localHomEquiv_apply (f : intertwiners source act) (y : Y) :
    ((localHomEquiv act e he source hsource f).1 y).1 = f.1 y := rfl

end LocalVectors


end ClassicalFPP.BalancedTensor

