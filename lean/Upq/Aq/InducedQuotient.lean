import Upq.Aq.RealFunctor
import Upq.GeneralCompact
import Upq.SimpleQuotient

/-! # Induction of a quotient of the inducing representation -/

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

namespace Induced
open Representations
attribute [local instance 100] LieRing.ofAssociativeRing

variable (H : Induced a σ D M) {f : V →ₗ[ℂ] U} {s : U →ₗ[ℂ] V}
  {A : Module.End ℂ M.V} (hf : Fibre.Map σ D R f) (hfs : ∀ v, f (s v) = v)
  (ha : Compact.Intertwines (G.units M) (G.units M) A) (he : ∀ v, H.ev (A v) = s (f (H.ev v)))

include he hfs in
private theorem quotient_kernel (v : M.V) (hv : A v = 0) : f (H.ev v) = 0 := by
  rw [← hfs (f _),← he,hv,map_zero,map_zero]

include ha he hfs hf in
private theorem stable_kernel : G.StableLie M A.ker := by
  let B := {y | ∃ v, A v = 0 ∧ ∃ z, A (M.action z v) = y}
  let S := Submodule.span ℂ B
  have stab : Compact.Stable (G.units M) S := by
    intro i j hij
    suffices S ≤ S.comap (G.units M i j) from fun _ hv ↦ this hv
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,z,rfl⟩
    let K := Axial.E G i j
    have hc (w : M.V) : A (M.action K w) = M.action K (A w) := ha ⟨(i,j),hij⟩ w
    change M.action K (A _) ∈ S
    have e : M.action K (M.action z v) =
        M.action ⁅K,z⁆ v + M.action z (M.action K v) := by
      rw [M.action.map_lie,LieRing.of_associative_ring_bracket,LinearMap.sub_apply,
        Module.End.mul_apply,Module.End.mul_apply,sub_add_cancel]
    rw [← hc,e,map_add]
    exact S.add_mem (Submodule.subset_span ⟨_,hv,_,rfl⟩)
      (Submodule.subset_span ⟨_,by rw [hc,hv,map_zero],_,rfl⟩)
  have vanish : S ≤ LinearMap.ker H.ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,z,rfl⟩
    let L : G.g →ₗ[ℂ] M.V := (LinearMap.applyₗ (R := ℂ) v).comp M.action.toLinearMap
    change (H.ev.comp (A.comp L)) z = 0
    apply a.span G (σ := σ)
    · intro i j hij
      change H.ev (A (G.units M i j v)) = 0
      rw [ha ⟨(i,j),hij⟩,hv,map_zero,map_zero]
    intro i j hij
    change H.ev (A (a.units G M i j v)) = 0
    rw [he,H.covariant _ _ hij,hf _ _ hij,H.quotient_kernel hfs he v hv,map_zero,map_zero]
  exact fun z v hv ↦ H.faithful stab vanish (Submodule.subset_span ⟨v,hv,z,rfl⟩)

include ha he in
private theorem compact_quotient (φ : M ⟶ N) (ho : Function.Surjective (linearMap φ))
    (hk : ∀ v, linearMap φ v = 0 ↔ A v = 0) (e : N.V →ₗ[ℂ] U)
    (ee : ∀ v, e (linearMap φ v) = f (H.ev v)) (hs : Fibre.OnLevi R D s) (hp : ∀ w, f (s w) = w)
    [FiniteDimensional ℂ W] (hr : Compact.Rational E) (g : W →ₗ[ℂ] U) (hg : LeviMap a E R g) :
    ∃! L : W →ₗ[ℂ] N.V, Compact.Intertwines E (G.units N) L ∧ e.comp L = g := by
  have hm : Compact.Intertwines (G.units M) (G.units N) (linearMap φ) :=
    fun _ _ ↦ (morphism_intertwines φ).1 _ _
  obtain ⟨L,⟨hl,hL⟩,_⟩ := H.compact W E hr _ (hg.post hs)
  refine ⟨(linearMap φ).comp L,⟨hm.comp hl,LinearMap.ext fun w ↦ ?_⟩,?_⟩
  · change e (linearMap φ (L w)) = g w
    rw [ee,show H.ev (L w) = s (g w) from DFunLike.congr_fun hL w,hp]
  rintro K ⟨hk',hK⟩
  obtain ⟨i,hi,hφ⟩ := G.compactSection φ ho
  have hz : A.comp (i.comp K - L) = 0 := by
    have hd : Compact.Intertwines E (G.units M) (i.comp K - L) := by
      intro ij w
      rw [LinearMap.sub_apply,hi.comp hk' ij,hl ij,LinearMap.sub_apply,map_sub]
    apply H.unique hr (ha.comp hd) (fun _ _ ↦ (map_zero _).symm)
    apply LinearMap.ext
    intro w
    change H.ev (A (i (K w) - L w)) = H.ev 0
    rw [he,map_sub,map_sub,← ee,hφ,show e (K w) = g w from DFunLike.congr_fun hK w,
      show H.ev (L w) = s (g w) from DFunLike.congr_fun hL w,hp,sub_self,map_zero,map_zero]
  exact LinearMap.ext fun w ↦ sub_eq_zero.mp (by
    have h := (hk (i (K w) - L w)).mpr (DFunLike.congr_fun hz w)
    rw [map_sub,hφ] at h
    exact h)

include hf hfs in
/-- A quotient map on the fibre which splits over the Levi induces a
quotient of the given principal series. Its kernel induces the kernel. -/
theorem quotient (hs : Fibre.OnLevi R D s) :
    ∃ (N : Representations.{0} G.pair) (φ : M ⟶ N) (J : Induced a σ R N),
      Function.Surjective (linearMap φ) ∧ J.ev.comp (linearMap φ) = f.comp H.ev := by
  obtain ⟨A,⟨ha,hA⟩,_⟩ := H.lift (G.differential_decomposition M).1 _
    ((H.levi.post hf.levi).post hs)
  have he (v) : H.ev (A v) = s (f (H.ev v)) := DFunLike.congr_fun hA v
  let S := CompactProduct.jointSubspace G A.ker (H.stable_kernel hf hfs ha he)
  let N : Representations.{0} G.pair := Langlands.HarishChandra.GK.quotient (X := M) S
  let φ : M ⟶ N := Langlands.HarishChandra.GK.projection (X := M) S
  have ho : Function.Surjective (linearMap φ) := S.toSubmodule.mkQ_surjective
  have hk (v) : linearMap φ v = 0 ↔ A v = 0 := Submodule.Quotient.mk_eq_zero S.toSubmodule
  let e : N.V →ₗ[ℂ] U := S.toSubmodule.liftQ (f.comp H.ev)
    (fun v hv ↦ H.quotient_kernel hfs he v hv)
  have ee (v) : e (linearMap φ v) = f (H.ev v) := rfl
  refine ⟨N,φ,⟨e,?_,fun _ _ _ _ _ ↦ H.compact_quotient ha he φ ho hk e ee hs hfs⟩,ho,rfl⟩
  intro i j hij v
  obtain ⟨w,rfl⟩ := ho v
  have hm : a.units G N i j (linearMap φ w) = linearMap φ (a.units G M i j w) :=
    ((morphism_intertwines φ).1 _ _).symm
  rw [hm,ee,ee,H.covariant _ _ hij,hf _ _ hij]

end Induced
end Upq.Aq.Pf.Isotropic
end
