import Upq.Aq.RealFunctor
import Upq.Aq.RealQuotient
import Upq.Aq.SeriesExact

/-! # Exactness of principal induction on the inducing fibres -/

noncomputable section
open ClassicalFPP CategoryTheory Finset Equiv
open scoped Classical TensorProduct
namespace Upq.Aq.Pf.Isotropic
open Angular CompactWeights WeylTensor
variable {p q h : ℕ} {G : UnitaryPair p q} {σ : Perm (Fin q)}
  {x : AllSlots q h → ℤ} {T : Representations.{0} G.pair}

variable {V U W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup W] [Module ℂ W]

variable {a : Axial p q h} {D : Units q h V} {R : Units q h U}
  {M N : Representations.{0} G.pair} {E : Compact.Action p q W}

namespace Induced
open Representations
variable (H : Induced a σ D M) (J : Induced a σ R N)
  {f : V →ₗ[ℂ] U} {L : Representations.{0} G.pair}

private theorem compact_map (φ : M ⟶ N) :
    Compact.Intertwines (G.units M) (G.units N) (linearMap φ) :=
  fun _ v ↦ (morphism_intertwines φ).1 _ v

private theorem restricted (hf : Fibre.Map σ D R f) {g : W →ₗ[ℂ] LinearMap.ker f}
    (hg : LeviMap a E (Fibre.restrict hf.kernel) g) : LeviMap a E D (f.ker.subtype.comp g) := by
  refine hg.post ⟨?_,?_⟩
  · exact fun _ v ↦ Fibre.restrict_apply hf.kernel le_rfl v
  exact fun i j v ↦ Fibre.restrict_apply hf.kernel (i := rest i) (j := rest j) le_rfl v

private theorem factor {i : L ⟶ M} {φ : M ⟶ N} (h : ExactPair i φ)
    {A : W →ₗ[ℂ] M.V} (ha : Compact.Intertwines E (G.units M) A)
    (hz : (linearMap φ).comp A = 0) :
    ∃ B : W →ₗ[ℂ] L.V, Compact.Intertwines E (G.units L) B ∧ (linearMap i).comp B = A := by
  obtain ⟨r,hr⟩ := (linearMap i).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h.inj)
  let B := r.comp A
  have hb (w) : linearMap i (B w) = A w := by
    obtain ⟨v,hv⟩ := h.lift (x := A w) (DFunLike.congr_fun hz w)
    simp only [B,LinearMap.comp_apply,← hv]
    rw [show r (linearMap i v) = v from DFunLike.congr_fun hr v]
  refine ⟨B,?_,LinearMap.ext hb⟩
  intro ij w
  apply h.inj
  rw [hb,ha ij,compact_map i ij,hb]

theorem kernel (hf : Fibre.Map σ D R f) {i : L ⟶ M} {φ : M ⟶ N}
    (h : ExactPair i φ) (he : J.ev.comp (linearMap φ) = f.comp H.ev) :
    Nonempty (Induced a σ (Fibre.restrict hf.kernel) L) := by
  let e : L.V →ₗ[ℂ] f.ker := (H.ev.comp (linearMap i)).codRestrict f.ker (by
    intro v
    change (f.comp H.ev) (linearMap i v) = 0
    rw [← he,LinearMap.comp_apply,h.zero,map_zero])
  have ee (v) : (e v).val = H.ev (linearMap i v) := rfl
  refine ⟨e,?_,?_⟩
  · intro k l hkl v
    apply Subtype.ext
    have hi : linearMap i (a.units G L k l v) = a.units G M k l (linearMap i v) :=
      (morphism_intertwines i).1 _ _
    rw [ee,hi,H.covariant k l hkl,Fibre.restrict_apply hf.kernel hkl,ee]
  intro W _ _ _ E hr g hg
  obtain ⟨A,⟨ha,hA⟩,hu⟩ := H.compact W E hr _ (restricted hf hg)
  have hz : (linearMap φ).comp A = 0 := by
    apply J.unique hr ((compact_map φ).comp ha) (fun _ _ ↦ (map_zero _).symm)
    rw [← LinearMap.comp_assoc,he,LinearMap.comp_assoc,hA,LinearMap.comp_zero]
    exact LinearMap.ext fun w ↦ (g w).property
  obtain ⟨B,hb,hB⟩ := factor h ha hz
  have aux (S : W →ₗ[ℂ] L.V) : e.comp S = g ↔
      H.ev.comp ((linearMap i).comp S) = f.ker.subtype.comp g :=
    ⟨fun h ↦ LinearMap.ext fun w ↦ congrArg Subtype.val (DFunLike.congr_fun h w),
     fun h ↦ LinearMap.ext fun w ↦ Subtype.ext (DFunLike.congr_fun h w)⟩
  refine ⟨B,⟨hb,(aux B).mpr (hB.symm ▸ hA)⟩,?_⟩
  rintro S ⟨hs,hs'⟩
  have ht := hu ((linearMap i).comp S) ⟨(compact_map i).comp hs,(aux S).mp hs'⟩
  exact LinearMap.ext fun w ↦ h.inj (DFunLike.congr_fun (ht.trans hB.symm) w)

end Induced


end Upq.Aq.Pf.Isotropic
end
