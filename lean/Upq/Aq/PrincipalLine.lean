import Upq.Aq.PrincipalAction

/-! # Evaluation with the trivial representation on the unpaired axes -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}

variable {L : Space (p-q)} {W : Type} [AddCommGroup W] [Module ℂ W] {E : Compact.Action p q W}

theorem trivial_levi {a : Axial p q (p-q)} {γ : Weight q} {ν : Fin q → ℝ}
    (e : L.V ≃ₗ[ℂ] ℂ) (he : ∀ i j v, e (L.E i j v) = 0)
    {f : W →ₗ[ℂ] L.V}
    (hf : LeviMap a E (Fibre.principal σ γ (2 • ν) L) f) :
    Axes.Levi a E γ (e.toLinearMap.comp f) := by
  constructor
  · intro i w
    change e (f (E (Axial.upper a i) (Axial.upper a i) w + E (.inr i) (.inr i) w)) = _
    rw [hf.paired,Fibre.paired_action (p := p) a,map_smul]; rfl
  intro i j w
  change e (f (E (Axial.extra a i) (Axial.extra a j) w)) = _
  rw [hf.residual]
  exact he i j _

variable {γ : Weight q} {ν : Fin q → ℝ} {M : Representations.{0} G.pair}
  (F : G.Flag M γ ν σ)
  (e : L.V ≃ₗ[ℂ] ℂ)
  (he : ∀ i j v, e (L.E i j v) = 0)

include he in
theorem trivial_differential :
    Fibre.Map σ (Axial.units F.a G M) (Fibre.principal σ γ (2 • ν) L) (e.symm.toLinearMap.comp F.ev) := by
  rintro ((i|i)|i) ((j|j)|j) hij v
  all_goals simp only [level] at hij
  all_goals try omega
  all_goals
    apply e.injective
    rw [LinearMap.comp_apply,LinearEquiv.coe_coe,e.apply_symm_apply]
  · rw [Axial.units,Axial.xx,map_smul,map_add,map_add,map_add]
    change F.ev (F.a.X (G.units M) i j v) = _
    by_cases h : i = j
    · subst j
      rw [F.differential.xx]
      simp only [Fibre.principal,Fibre.holomorphic F.a,ite_true,LinearMap.smul_apply,LinearMap.id_apply,
        map_smul,LinearMap.comp_apply,LinearEquiv.coe_coe,e.apply_symm_apply,smul_eq_mul]
    have h' : σ.symm i < σ.symm j := lt_of_le_of_ne (by omega) (σ.symm.injective.ne h)
    rw [F.differential.xUpper i j h']
    simp [Fibre.principal,h]
  · rw [Axial.units,Axial.xy,map_smul,map_sub,map_add,map_sub]
    change F.ev (F.a.N (G.units M) i j v) = _
    rw [F.differential.xy]
    simp [Fibre.principal]
  · rw [Axial.units,Axial.x_extra,map_add,LinearMap.add_apply]
    exact (F.differential.xExtra i j v).trans (map_zero e).symm
  · rw [Axial.units,Axial.yy,map_smul,map_add,map_sub,map_sub]
    change F.ev (F.a.Y (G.units M) i j v) = _
    by_cases h : i = j
    · subst j
      rw [F.differential.yy]
      simp only [Fibre.principal,Fibre.antiholomorphic F.a,ite_true,LinearMap.smul_apply,LinearMap.id_apply,
        map_smul,LinearMap.comp_apply,LinearEquiv.coe_coe,e.apply_symm_apply,smul_eq_mul]
    have h' : σ.symm j < σ.symm i := lt_of_le_of_ne (by omega) (σ.symm.injective.ne (Ne.symm h))
    rw [F.differential.yLower i j h']
    simp [Fibre.principal,h]
  · rw [Axial.units,Axial.extra_y,map_smul,map_sub,LinearMap.smul_apply,LinearMap.sub_apply,map_smul]
    exact (congrArg ((2:ℂ)⁻¹ • ·) (F.differential.extraY i j v)).trans
      ((smul_zero _).trans (map_zero e).symm)
  rw [Axial.units,Axial.extra_extra]
  exact (F.compact.1.2 i j v).trans (he i j _).symm


def trivial_induction :
    Induced (G := G) F.a σ (Fibre.principal σ γ (2 • ν) L) M := by
  refine ⟨e.symm.toLinearMap.comp F.ev,trivial_differential F e he,?_⟩
  intro W _ _ _ E hr f hf
  obtain ⟨S,⟨hs,hS⟩,hu⟩ := F.compact.2 W E hr _ (trivial_levi e he hf)
  have aux (A : W →ₗ[ℂ] M.V) :
      (e.symm.toLinearMap.comp F.ev).comp A = f ↔ F.ev.comp A = e.toLinearMap.comp f := by
    rw [LinearMap.ext_iff,LinearMap.ext_iff]
    exact forall_congr' fun w ↦ e.symm_apply_eq
  exact ⟨S,⟨hs,(aux S).mpr hS⟩,fun A h ↦ hu A ⟨h.1,(aux A).mp h.2⟩⟩

include he in
theorem trivial_realizes :
    Nonempty (Induced (G := G) F.a σ (Fibre.principal σ γ (2 • ν) L) M) := ⟨trivial_induction F e he⟩

include F in
theorem principal_line :
    Nonempty (Induced (G := G) F.a σ (Fibre.principal σ γ (2 • ν) (Space.unitType (p-q))) M) :=
  trivial_realizes F (LinearEquiv.refl ℂ ℂ) (fun _ _ _ ↦ rfl)

end Upq.Aq.Pf.Isotropic

end
