import Upq.Aq.RealInduced

/-! # Maps induced by morphisms of the evaluation fibres -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

variable {V U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]

variable {a : Axial p q h} {D : Units q h V} {R : Units q h U}
  {M N : Representations.{0} G.pair} {E : Compact.Action p q W}

namespace Induced
open Representations
attribute [local instance 100] LieRing.ofAssociativeRing
variable (H : Induced a σ D M) (J : Induced a σ R N)

private def defect (A : M.V →ₗ[ℂ] N.V) (v : M.V) : G.g →ₗ[ℂ] N.V where
  toFun z := A (M.action z v) - N.action z (A v)
  map_add' := by intros; simp only [map_add,LinearMap.add_apply]; abel
  map_smul' := by intros; simp only [map_smul,LinearMap.smul_apply,RingHom.id_apply,smul_sub]

private theorem commute {A : M.V →ₗ[ℂ] N.V}
    (ha : Compact.Intertwines (G.units M) (G.units N) A)
    {i j : Index p q} (hij : sign i = sign j) (v : M.V) (z : G.g) :
    G.units N i j (defect A v z) =
      defect A (G.units M i j v) z + defect A v ⁅Axial.E G i j,z⁆ := by
  have he (v : M.V) : A (M.action (Axial.E G i j) v) = N.action (Axial.E G i j) (A v) :=
    ha ⟨(i,j),hij⟩ v
  change N.action (Axial.E G i j) _ = defect A (M.action (Axial.E G i j) v) z + _
  simp only [defect,LinearMap.coe_mk,AddHom.coe_mk,map_sub,M.action.map_lie,N.action.map_lie,
    LieRing.of_associative_ring_bracket,LinearMap.sub_apply,Module.End.mul_apply,he]
  abel

private theorem stable {A : M.V →ₗ[ℂ] N.V}
    (ha : Compact.Intertwines (G.units M) (G.units N) A) :
    Compact.Stable (G.units N) (Submodule.span ℂ {y | ∃ v z, defect A v z = y}) := by
  intro i j hij
  let S := Submodule.span ℂ {y | ∃ v z, defect A v z = y}
  suffices S ≤ S.comap (G.units N i j) from fun _ hv ↦ this hv
  apply Submodule.span_le.mpr
  rintro _ ⟨v,z,rfl⟩
  change G.units N i j (defect A v z) ∈ S
  rw [commute ha hij]
  exact S.add_mem (Submodule.subset_span ⟨_,_,rfl⟩) (Submodule.subset_span ⟨_,_,rfl⟩)

theorem equivariant_of_covariant {g : M.V →ₗ[ℂ] U} (hg : Fibre.Map σ (a.units G M) R g)
    {A : M.V →ₗ[ℂ] N.V} (ha : Compact.Intertwines (G.units M) (G.units N) A)
    (he : J.ev.comp A = g) : M.Intertwines N A := by
  apply CompactProduct.intertwines G
  intro z v
  apply sub_eq_zero.mp
  refine J.faithful (stable ha) ?_ (Submodule.subset_span ⟨v,z,rfl⟩)
  apply Submodule.span_le.mpr
  rintro _ ⟨w,y,rfl⟩
  change (J.ev.comp (defect A w)) y = 0
  apply a.span G (σ := σ)
  · intro i j hij
    have h : A (M.action (Axial.E G i j) w) = N.action (Axial.E G i j) (A w) := ha ⟨(i,j),hij⟩ w
    exact (congrArg J.ev (sub_eq_zero.mpr h)).trans (map_zero _)
  intro i j hij
  change J.ev (A (a.units G M i j w) - a.units G N i j (A w)) = 0
  have h (u : M.V) : J.ev (A u) = g u := DFunLike.congr_fun he _
  rw [map_sub,h,hg i j hij,J.covariant i j hij,h,sub_self]

theorem map_of_covariant {g : M.V →ₗ[ℂ] U} (hg : Fibre.Map σ (a.units G M) R g) :
    ∃ φ : M ⟶ N, J.ev.comp (linearMap φ) = g := by
  obtain ⟨A,⟨ha,he⟩,_⟩ := J.lift (G.differential_decomposition M).1 _ (levi_of_covariant hg)
  exact ⟨ofMap A (J.equivariant_of_covariant hg ha he),he⟩

theorem equivariant {f : V →ₗ[ℂ] U} (hf : Fibre.Map σ D R f)
    {A : M.V →ₗ[ℂ] N.V} (ha : Compact.Intertwines (G.units M) (G.units N) A)
    (he : J.ev.comp A = f.comp H.ev) : M.Intertwines N A := by
  refine J.equivariant_of_covariant (g := f.comp H.ev) ?_ ha he
  intro i j hij v
  rw [LinearMap.comp_apply,LinearMap.comp_apply,H.covariant i j hij,hf i j hij]

theorem map {f : V →ₗ[ℂ] U} (hf : Fibre.Map σ D R f) :
    ∃ φ : M ⟶ N, J.ev.comp (linearMap φ) = f.comp H.ev := by
  obtain ⟨A,⟨ha,he⟩,_⟩ := J.lift (G.differential_decomposition M).1 _ (H.levi.post hf.levi)
  exact ⟨ofMap A (H.equivariant J hf ha he),he⟩

theorem onto {f : V →ₗ[ℂ] U} {s : U →ₗ[ℂ] V} (hs : Fibre.OnLevi R D s)
    (hfs : ∀ u, f (s u) = u) {φ : M ⟶ N} (he : J.ev.comp (linearMap φ) = f.comp H.ev) :
    Function.Surjective (linearMap φ) := by
  have hr := (G.differential_decomposition N).1
  obtain ⟨A,⟨ha,e⟩,_⟩ := H.lift hr _ (J.levi.post hs)
  have hi : Compact.Intertwines (G.units M) (G.units N) (linearMap φ) :=
    fun ij v ↦ (morphism_intertwines φ).1 _ v
  have hh : (linearMap φ).comp A = LinearMap.id := by
    apply J.unique hr (hi.comp ha) (fun _ _ ↦ rfl)
    rw [← LinearMap.comp_assoc,he,LinearMap.comp_assoc,e]
    exact LinearMap.ext fun v ↦ hfs _
  exact fun v ↦ ⟨A v,DFunLike.congr_fun hh v⟩

end Induced


end Upq.Aq.Pf.Isotropic
end
