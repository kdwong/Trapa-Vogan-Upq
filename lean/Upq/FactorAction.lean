import Upq.Highest

/-! # Endomorphisms preserving the intermediate compact types -/

noncomputable section
namespace Upq
namespace Compact
open TensorPair
variable {p q : ℕ} {V W : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem Intertwines.dual_map {L : V →ₗ[ℂ] W} {E : Action p q V} {F : Action p q W}
    (h : Intertwines E F L) : Intertwines (dual E) (dual F) (L.compLeft (Index p q)) := by
  rintro ⟨⟨i,j⟩,hij⟩ x
  ext k
  by_cases hk : k = j <;> simp [h ⟨(i,j),hij⟩, hk]

theorem Intertwines.defining_map {L : V →ₗ[ℂ] W} {E : Action p q V} {F : Action p q W}
    (h : Intertwines E F L) :
    Intertwines (defining E) (defining F) (L.compLeft (Index p q)) := by
  rintro ⟨⟨i,j⟩,hij⟩ x
  ext k
  by_cases hk : k = i <;> simp [h ⟨(i,j),hij⟩, hk]

theorem Intertwines.coupled_map {L : V →ₗ[ℂ] W} {E : Action p q V} {F : Action p q W}
    (h : Intertwines E F L) :
    Intertwines (coupled E) (coupled F) ((L.compLeft (Index p q)).compLeft (Index p q)) :=
  h.defining_map.dual_map

theorem transpose_equivariant (E : Action p q V) :
    Intertwines (coupled E) (defining (dual E)) transpose.toLinearMap :=
  fun ij ↦ transpose_coupled E ij.val.1 ij.val.2

theorem untranspose_equivariant (E : Action p q V) :
    Intertwines (defining (dual E)) (coupled E) transpose.symm.toLinearMap := by
  rintro ⟨⟨i,j⟩,_⟩ x
  apply transpose.injective
  change transpose (transpose.symm _) = _
  rw [LinearEquiv.apply_symm_apply, transpose_coupled]
  rfl

/-- Endomorphisms acting by the same equivariant map on each slice
of the tensor, in the order determined by e. -/
def actsThrough {ι : Type*} (F : Action p q W) (e : V ≃ₗ[ℂ] (ι → W)) (T : Module.End ℂ V) :
    Prop := ∃ L : Module.End ℂ W, Intertwines F F L ∧ ∀ x i, e (T x) i = L (e x i)

theorem actsThrough_adjoin {ι : Type*} {F : Action p q W} {e : V ≃ₗ[ℂ] (ι → W)}
    {S : Set (Module.End ℂ V)} (hS : ∀ a ∈ S, actsThrough F e a)
    {T : Module.End ℂ V} (h : T ∈ Algebra.adjoin ℂ S) : actsThrough F e T := by
  induction h using Algebra.adjoin_induction with
  | mem a ha => exact hS a ha
  | algebraMap c =>
    refine ⟨_, Intertwines.scalar F c, ?_⟩
    intro x i
    simp [Module.algebraMap_end_apply]
  | add a b _ _ ha hb =>
    obtain ⟨A,hA,h₁⟩ := ha
    obtain ⟨B,hB,h₂⟩ := hb
    exact ⟨A+B, hA.add hB, by intro x i; simp [h₁,h₂]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨A,hA,h₁⟩ := ha
    obtain ⟨B,hB,h₂⟩ := hb
    exact ⟨A.comp B,hA.comp hB,by intro x i; simp [h₁,h₂]⟩

variable {E : Action p q V} {T : Module.End ℂ (Space (Index p q) V)}

theorem first_slices (hE : MatrixUnits E) (h : T ∈ firstAlgebra E sign) :
    actsThrough (dual E) transpose T := by
  apply actsThrough_adjoin _ h
  rintro a (rfl|ha)
  · exact ⟨signMap sign, fun ij ↦ equivariant_sign_dual E sign ij.property, fun _ _ ↦ rfl⟩
  · rw [Set.mem_singleton_iff] at ha
    subst a
    exact ⟨dualMatrix E, fun ij ↦ equivariant_dual E hE ij.val.1 ij.val.2, fun _ _ ↦ rfl⟩

theorem second_slices (hE : MatrixUnits E) (h : T ∈ secondAlgebra E sign) :
    actsThrough (defining E) (LinearEquiv.refl ℂ _) T := by
  apply actsThrough_adjoin _ h
  rintro a (rfl|ha)
  · exact ⟨signMap sign, fun ij ↦ equivariant_sign_defining E sign ij.property, fun _ _ ↦ rfl⟩
  · rw [Set.mem_singleton_iff] at ha
    subst a
    exact ⟨definingMatrix E, fun ij ↦ equivariant_defining E hE ij.val.1 ij.val.2, fun _ _ ↦ rfl⟩

theorem first_intertwines (hE : MatrixUnits E) (h : T ∈ firstAlgebra E sign) :
    Intertwines (coupled E) (coupled E) T := by
  obtain ⟨L,hL,he⟩ := first_slices hE h
  have ht : T = transpose.symm.toLinearMap.comp
      ((L.compLeft (Index p q)).comp transpose.toLinearMap) :=
    LinearMap.ext fun x ↦ funext fun i ↦ funext fun j ↦ congrFun (he x j) i
  rw [ht]
  exact (untranspose_equivariant E).comp (hL.defining_map.comp (transpose_equivariant E))

theorem second_intertwines (hE : MatrixUnits E) (h : T ∈ secondAlgebra E sign) :
    Intertwines (coupled E) (coupled E) T := by
  obtain ⟨L,hL,he⟩ := second_slices hE h
  have ht : T = L.compLeft (Index p q) := LinearMap.ext fun x ↦ funext (he x)
  rw [ht]
  exact hL.dual_map

end Compact
end Upq
