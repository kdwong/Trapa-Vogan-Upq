import Upq.Aq.RealFunctor

/-! # Compact conjugation of the paired coordinates in real induction -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

variable {V U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]

variable {a b : Axial p q h} {D : Units q h V} {R : Units q h U}
  {M N : Representations.{0} G.pair} {E : Compact.Action p q W}

attribute [local instance 100] LieRing.ofAssociativeRing
namespace Axial
open Rows ClassicalFPP.RationalComodule ClassicalFPP.SectionFour ClassicalFPP.SectionSix
attribute [local instance] AlgHom.convGroup

def slots (ρ : Perm (Fin q)) : Perm (AllSlots q h) :=
  sumCongr (sumCongr ρ ρ) (Equiv.refl (Fin h))

@[simp] theorem slots_pos (ρ : Perm (Fin q)) (i) : slots ρ (pos i : AllSlots q h) = pos (ρ i) := rfl
@[simp] theorem slots_neg (ρ : Perm (Fin q)) (i) : slots ρ (neg i : AllSlots q h) = neg (ρ i) := rfl
@[simp] theorem slots_rest (ρ : Perm (Fin q)) (i : Fin h) : slots ρ (rest i) = rest i := rfl

theorem slots_level (ρ σ : Perm (Fin q)) (i : AllSlots q h) :
    level (ρ * σ) (slots ρ i) = level σ i := by
  have he (j) : (ρ * σ).symm (ρ j) = σ.symm j := by
    rw [Equiv.symm_apply_eq,Perm.mul_apply,Equiv.apply_symm_apply]
  rcases i with (i|i)|i <;> simp [level,he]

def rearrange (a b : Axial p q h) (ρ : Perm (Fin q)) : Perm (Index p q) :=
  Equiv.sumCongr (a.symm.trans ((sumCongr ρ (Equiv.refl (Fin h))).trans b)) ρ

variable (ρ : Perm (Fin q))

@[simp] theorem sign_rearrange (a b : Axial p q h) (i) :
    sign (rearrange a b ρ i) = sign i := by cases i <;> rfl

@[simp] theorem rearrange_left (a b : Axial p q h) (i) :
    rearrange a b ρ (.inl (a i)) = .inl (b (sumCongr ρ (Equiv.refl (Fin h)) i)) := by simp [rearrange]

@[simp] theorem rearrange_right (a b : Axial p q h) (i) :
    rearrange a b ρ (.inr i) = .inr (ρ i) := rfl

theorem change_test [FiniteDimensional ℂ W] (a b : Axial p q h) (hr : Compact.Rational E) :
    Compact.Rational (fun i j ↦ E (rearrange a b ρ i) (rearrange a b ρ j)) := by
  refine ⟨?_,fun _ ↦ ⟨⊤,Submodule.mem_top,fun _ _ _ _ _ ↦ Submodule.mem_top,
    inferInstance⟩,?_⟩
  · intro i j k l hij hkl v
    rw [hr.bracket _ _ _ _ (by simpa using hij) (by simpa using hkl)]
    simp only [Equiv.apply_eq_iff_eq]
  intro v
  apply Submodule.span_mono _ (hr.integral v)
  rintro x ⟨z,hz⟩
  exact ⟨z ∘ rearrange a b ρ, fun i ↦ hz _⟩

/-- The compact permutation carries every ambient matrix unit to
the corresponding unit in the new coordinates. -/
theorem change_units (G : UnitaryPair p q) (M : Representations.{0} G.pair)
    (a b : Axial p q h) :
    ∃ e : M.V ≃ₗ[ℂ] M.V, ∀ i j v,
      e (G.units M i j v) = G.units M (rearrange a b ρ i) (rearrange a b ρ j) (e v) := by
  let τ : Perm (Fin p) := a.symm.trans ((sumCongr ρ (Equiv.refl (Fin h))).trans b)
  let k := permutation G τ⁻¹ ρ⁻¹
  refine ⟨LinearMap.GeneralLinearGroup.toLinearEquiv
    ((pointRepresentation M.coaction).asGroupHom k),?_⟩
  intro i j v
  have h : atPoint k.ofConv G.pair.adjoint (Axial.E G i j) =
      Axial.E G (rearrange a b ρ i) (rearrange a b ρ j) := by
    apply G.coords.lie.injective
    change G.coords.lie (atPoint k.ofConv G.pair.adjoint (E G i j)) = G.coords.lie (E G _ _)
    rw [MatrixPair.adjoint,E,E,G.coords.lie_generatorUnit,G.coords.lie_generatorUnit,
      show k = permutation G τ⁻¹ ρ⁻¹ from rfl,permutation_inverse,inv_inv,inv_inv,permutation_matrix,permutation_matrix]
    have he : reorder τ⁻¹ ρ⁻¹ = (reorder τ ρ).symm := rfl
    rw [he,Equiv.Perm.permMatrix,Equiv.Perm.permMatrix,
      PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
    ext u w
    simp only [Matrix.submatrix_apply,Matrix.single_apply,id_eq,Equiv.eq_symm_apply]
    simp [reorder,rearrange,τ]
  change atPoint k.ofConv M.coaction (M.action (Axial.E G i j) v) = _
  rw [M.atPoint_action,h]
  rfl

theorem change_roots {e : M.V ≃ₗ[ℂ] M.V}
    (he : ∀ i j v, e (G.units M i j v) =
      G.units M (rearrange a b ρ i) (rearrange a b ρ j) (e v))
    (i j : AllSlots q h) (hij : level σ i ≤ level σ j) (v) :
    e (a.units G M i j v) = b.units G M (slots ρ i) (slots ρ j) (e v) := by
  have hu (i j v) : e (M.action (E G i j) v) =
      M.action (E G (rearrange a b ρ i) (rearrange a b ρ j)) (e v) := he i j v
  rcases i with (i|i)|i <;> rcases j with (j|j)|j <;> simp only [level] at hij <;> try omega
  all_goals simp only [slots_pos,slots_neg,slots_rest,units,xx,yy,xy,x_extra,extra_y,extra_extra,upper,extra,map_add,map_sub,
    map_smul,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,hu,
    rearrange_left,rearrange_right,sumCongr_apply,Sum.map_inl,Sum.map_inr,refl_apply]

end Axial
open Axial

theorem Induced.permute (H : Induced a σ D M) (b : Axial p q h) (ρ : Perm (Fin q))
    {D' : Units q h V} (hd : ∀ i j, D' (slots ρ i) (slots ρ j) = D i j) :
    Nonempty (Induced b (ρ * σ) D' M) := by
  obtain ⟨e,he⟩ := change_units ρ G M a b
  refine ⟨H.ev.comp e.symm.toLinearMap,?_,?_⟩
  · intro i j hij v
    obtain ⟨i,rfl⟩ := (slots (h := h) ρ).surjective i
    obtain ⟨j,rfl⟩ := (slots (h := h) ρ).surjective j
    obtain ⟨w,rfl⟩ := e.surjective v
    rw [slots_level,slots_level] at hij
    rw [← change_roots ρ he i j hij,hd,LinearMap.comp_apply,LinearMap.comp_apply]
    simpa using H.covariant i j hij w
  intro W _ _ _ E hr f hf
  let F := fun i j ↦ E (Axial.rearrange a b ρ i) (Axial.rearrange a b ρ j)
  have hg : LeviMap a F D f := by
    constructor
    · intro i w
      rw [← hd (pos i) (pos i),← hd (neg i) (neg i)]
      simpa [F,upper] using hf.paired (ρ i) w
    intro i j w
    rw [← hd (rest i) (rest j)]
    simpa [F,extra] using hf.residual i j w
  obtain ⟨S,⟨hs,hS⟩,hu⟩ := H.compact _ F (change_test ρ a b hr) f hg
  refine ⟨e.toLinearMap.comp S,⟨?_,?_⟩,?_⟩
  · rintro ⟨⟨i,j⟩,hij⟩ w
    change e (S (E i j w)) = G.units M i j (e (S w))
    obtain ⟨k,rfl⟩ := (Axial.rearrange a b ρ).surjective i
    obtain ⟨l,rfl⟩ := (Axial.rearrange a b ρ).surjective j
    change sign (Axial.rearrange a b ρ k) = sign (Axial.rearrange a b ρ l) at hij
    simp only [sign_rearrange] at hij
    rw [← he]
    exact congrArg e (hs ⟨(k,l),hij⟩ w)
  · apply LinearMap.ext
    intro w
    simpa using DFunLike.congr_fun hS w
  rintro L ⟨hl,hL⟩
  have eq : e.symm.toLinearMap.comp L = S := by
    refine hu _ ⟨?_,by rw [← LinearMap.comp_assoc]; exact hL⟩
    rintro ⟨⟨i,j⟩,hij⟩ w
    change e.symm (L (F i j w)) = G.units M i j (e.symm (L w))
    apply e.injective
    rw [e.apply_symm_apply,he,e.apply_symm_apply]
    exact hl ⟨(Axial.rearrange a b ρ i,Axial.rearrange a b ρ j),by simp only [sign_rearrange]; exact hij⟩ w
  rw [← eq]
  ext w
  simp

theorem Induced.change (H : Induced a σ D M) (b : Axial p q h) :
    Nonempty (Induced b σ D M) := by
  have he (i : AllSlots q h) : slots 1 i = i := by rcases i with (i|i)|i <;> rfl
  simpa only [one_mul] using H.permute b 1 (D' := D) (by intros; rw [he,he])

end Upq.Aq.Pf.Isotropic
end
