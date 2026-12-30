import Upq.CyclicFactor

/-! # A bilinear intertwiner for two commuting actions -/

noncomputable section
open LinearMap
namespace Upq.Angular.Space
variable {a b : ℕ} {L : Space a} {N : Space b} {δ : Weight a} {η : Weight b}
    {U : Type} [AddCommGroup U] [Module ℂ U] {E : Fin a → Fin a → Module.End ℂ U}
    {T : Fin b → Fin b → Module.End ℂ U} {f : L.V →ₗ[ℂ] U} {g : N.V →ₗ[ℂ] U}

theorem Morphism.commute (hf : f ∈ L.intertwiners E) (R : Module.End ℂ U)
    (h : ∀ i j u, E i j (R u) = R (E i j u)) : R ∘ₗ f ∈ L.intertwiners E :=
  fun ij u ↦ (congrArg R (hf ij u)).trans (h ij.1 ij.2 (f u)).symm

theorem simultaneous_map (hl : L.Simple δ) (hn : N.Simple η)
    (hc : ∀ i j k l u, E i j (T k l u) = T k l (E i j u))
    (hf : f ∈ L.intertwiners E) (hg : g ∈ N.intertwiners T)
    {x : L.V} {y : N.V} (hx : x ≠ 0) (hy : y ≠ 0) (he : f x = g y) :
    ∃ F : L.V →ₗ[ℂ] N.V →ₗ[ℂ] U, F x y = f x ∧
      (∀ i j u v, E i j (F u v) = F (L.E i j u) v) ∧
      (∀ k l u v, T k l (F u v) = F u (N.E k l v)) := by
  let H := L.intertwiners E
  let ev : H →ₗ[ℂ] U := (LinearMap.applyₗ (R := ℂ) x).comp H.subtype
  have hi : Function.Injective ev :=
    fun p q e ↦ Subtype.ext (hl.morphism_ext hx p.property q.property e)
  have hr (v) : g v ∈ ev.range := by
    refine hn.mem_stable (S := ev.range.comap g) ?_ hy ⟨⟨f,hf⟩,he⟩ v
    rintro k l w ⟨p,hp⟩
    exact ⟨⟨T k l ∘ₗ p.val,Morphism.commute p.property _ (fun i j ↦ hc i j k l)⟩,
      (congrArg (T k l) hp).trans (hg (k,l) w).symm⟩
  let B := (LinearEquiv.ofInjective ev hi).symm.toLinearMap.comp (g.codRestrict _ hr)
  have ep (v) : (B v).val x = g v :=
    LinearEquiv.ofInjective_symm_apply ev (h := hi) (g.codRestrict _ hr v)
  refine ⟨(H.subtype.comp B).flip,(ep y).trans he.symm,fun i j u v ↦ ((B v).property (i,j) u).symm,?_⟩
  intro k l u v
  have e := hl.morphism_ext hx (Morphism.commute (B v).property (T k l) (fun i j ↦ hc i j k l))
    (B (N.E k l v)).property (by rw [comp_apply,ep,ep]; exact (hg (k,l) v).symm)
  exact LinearMap.congr_fun e u

end Upq.Angular.Space
