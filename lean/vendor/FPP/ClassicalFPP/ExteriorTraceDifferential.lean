import ClassicalFPP.ExteriorActionProduct

noncomputable section

namespace ClassicalFPP.LieCochain

variable {W E : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup E] [Module ℂ E] {n : ℕ}

theorem argumentAction_top (hm : Module.finrank ℂ W = n) (D : Module.End ℂ W)
    (f : Cochain W E n) : argumentAction D n f = LinearMap.trace ℂ W D • f := by
  let F := exteriorPower.alternatingMapLinearEquiv f
  have h : ∀ x : ⋀[ℂ]^n W, exteriorAction D n x = LinearMap.trace ℂ W D • x := by
    subst n
    exact topExteriorAction_eq_trace D
  apply AlternatingMap.ext
  intro v
  simp only [argumentAction_apply, AlternatingMap.smul_apply,
    ← exteriorPower.alternatingMapLinearEquiv_apply_ιMulti f, ← map_sum]
  change F (∑ i, exteriorPower.ιMulti ℂ n (Function.update v i (D (v i)))) =
    LinearMap.trace ℂ W D • F (exteriorPower.ιMulti ℂ n v)
  rw [← exteriorAction_apply, h, map_smul]

variable (b : W →ₗ[ℂ] W →ₗ[ℂ] W)

/-- The trace of the bracket acts by scalars on the coefficient space. -/
def determinantCoefficientAction : W →ₗ[ℂ] Module.End ℂ E :=
  (Algebra.linearMap ℂ (Module.End ℂ E)).comp ((LinearMap.trace ℂ W).comp b)

/-- Insertion in a top cochain is closed for the coefficient action twisted by the trace
of the bracket. This is the determinant cancellation in the Cartan formula. -/
theorem differential_insert_top_trace (hm : Module.finrank ℂ W = n + 1)
    (hsk : ∀ x y, b y x = -b x y) (x : W) (f : Cochain W E (n + 1)) :
    differential (determinantCoefficientAction (E := E) b) b n (insert x f) = 0 := by
  let ρ := determinantCoefficientAction (E := E) b
  have hd : differential ρ b (n + 1) f = 0 := by
    apply AlternatingMap.ext
    intro v
    rw [AlternatingMap.zero_apply]
    apply AlternatingMap.map_linearDependent
    intro hv
    have h := hv.fintype_card_le_finrank
    rw [Fintype.card_fin, hm] at h
    omega
  have h := cartan ρ b hsk x f
  rw [hd, map_zero, zero_add] at h
  rw [h]
  apply AlternatingMap.ext
  intro v
  change ((ρ x).compAlternatingMapₗ ℂ f - argumentAction (b x) (n + 1) f) v = 0
  rw [argumentAction_top hm]
  simp only [AlternatingMap.sub_apply, AlternatingMap.smul_apply]
  change (Algebra.linearMap ℂ (Module.End ℂ E) (LinearMap.trace ℂ W (b x))) (f v) -
    LinearMap.trace ℂ W (b x) • f v = 0
  change (LinearMap.trace ℂ W (b x)) • f v - (LinearMap.trace ℂ W (b x)) • f v = 0
  exact sub_self _

private theorem exists_insert_top (hm : Module.finrank ℂ W = n + 1)
    (g : Cochain W ℂ n) : ∃ (x : W) (f : Cochain W ℂ (n + 1)), insert x f = g := by
  letI : FiniteDimensional ℂ (⋀[ℂ]^(1 + n) W) :=
    Module.Finite.of_basis ((Module.finBasis ℂ W).exteriorPower (1 + n))
  have hs : Module.finrank ℂ W = 1 + n := hm.trans (Nat.add_comm n 1)
  have hp : 0 < Module.finrank ℂ (Module.Dual ℂ (⋀[ℂ]^(1 + n) W)) := by
    rw [Subspace.dual_finrank_eq, exteriorPower.finrank_eq, hs, Nat.choose_self]
    decide
  obtain ⟨ω, hω⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  let e := exteriorVolumeDuality hs ω hω
  obtain ⟨w, hw⟩ := e.surjective (exteriorPower.alternatingMapLinearEquiv g)
  let x := exteriorPower.oneEquiv ℂ W w
  let F : Cochain W ℂ (1 + n) := exteriorPower.alternatingMapLinearEquiv.symm ω
  let c := finCongr (Nat.add_comm 1 n)
  refine ⟨x, F.domDomCongr c, AlternatingMap.ext fun v ↦ ?_⟩
  have hv : (Matrix.vecCons x v) ∘ c = Fin.append (fun _ : Fin 1 ↦ x) v := by
    funext i
    refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) i
    · rw [Fin.append_left, Function.comp_apply,
        show c (a.castAdd n) = 0 from Fin.ext (by simpa [c] using congrArg Fin.val (Fin.eq_zero a))]
      exact Matrix.cons_val_zero x v
    · rw [Fin.append_right, Function.comp_apply,
        show c (a.natAdd 1) = a.succ from Fin.ext (by simp [c, Fin.val_natAdd, Nat.add_comm])]
      exact Matrix.cons_val_succ x v a
  change F ((Matrix.vecCons x v) ∘ c) = g v
  rw [hv]
  have h₁ : exteriorPower.ιMulti ℂ 1 (fun _ ↦ x) = w :=
    (exteriorPower.oneEquiv ℂ W).injective (exteriorPower.oneEquiv_ιMulti _)
  have h₂ : wedgeProduct (exteriorPower.ιMulti ℂ 1 (fun _ ↦ x)) (exteriorPower.ιMulti ℂ n v) =
      exteriorPower.ιMulti ℂ (1 + n) (Fin.append (fun _ : Fin 1 ↦ x) v) :=
    Subtype.ext (ExteriorAlgebra.ιMulti_mul_ιMulti _ _)
  calc
    _ = ω (exteriorPower.ιMulti ℂ (1 + n) (Fin.append (fun _ : Fin 1 ↦ x) v)) := by
      rw [← exteriorPower.alternatingMapLinearEquiv_apply_ιMulti F]
      exact congrArg (fun f : Module.Dual ℂ (⋀[ℂ]^(1 + n) W) ↦ f _) (LinearEquiv.apply_symm_apply _ _)
    _ = e w (exteriorPower.ιMulti ℂ n v) := by rw [← h₂, h₁]; rfl
    _ = g v := by rw [hw, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]

/-- The differential into the top exterior degree vanishes for the determinant coefficient
action, expressed in any nonzero scalar coordinate on the determinant line. -/
theorem differential_top_trace (hm : Module.finrank ℂ W = n + 1)
    (hsk : ∀ x y, b y x = -b x y) (g : Cochain W ℂ n) :
    differential (determinantCoefficientAction (E := ℂ) b) b n g = 0 := by
  obtain ⟨x, f, rfl⟩ := exists_insert_top hm g
  exact differential_insert_top_trace b hm hsk x f

end ClassicalFPP.LieCochain
