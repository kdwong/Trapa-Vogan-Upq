import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.OppositeHarishChandraReflection

/-! Rank-one Cartan evaluation with an arbitrary abelian Cartan factor.
These arguments retain central directions and do not require a
nondegenerate Killing form on the ambient Lie algebra. -/

noncomputable section
open scoped TensorProduct Classical
open LieAlgebra LieModule TauCeti.UniversalEnvelopingAlgebra Langlands.RealCoveringGroups

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionFour

attribute [local instance 100] LieRing.ofAssociativeRing
variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ
local notation "i" b => TauCeti.UniversalEnvelopingAlgebra.map ℂ (LieSubalgebra.incl b)
local notation "ev" d => UniversalEnvelopingAlgebra.lift ℂ d

/-- In a relative PBW decomposition, evaluation by a character on the left
factor is equivariant for multiplication by that factor and fixes the
right enveloping factor. -/
private theorem exists_enveloping_projection_of_left_character
    (b n : LieSubalgebra ℂ g) (hc : IsCompl b.toSubmodule n.toSubmodule)
    (χ : U b →ₐ[ℂ] ℂ) :
    ∃ L : U g →ₗ[ℂ] U n,
      (∀ c a, L ((i b) c * a) = χ c • L a) ∧
      (∀ a, L ((i n) a) = a) := by
  let e := LieSubalgebra.mulEquiv b n hc
  let L : U g →ₗ[ℂ] U n :=
    ((TensorProduct.lid ℂ (U n)).toLinearMap.comp
      (TensorProduct.map χ.toLinearMap (LinearMap.id : U n →ₗ[ℂ] U n))).comp e.symm.toLinearMap
  have hp (c : U b) (a : U n) : L ((i b) c * (i n) a) = χ c • a := by
    change TensorProduct.lid ℂ (U n)
      (TensorProduct.map χ.toLinearMap (LinearMap.id : U n →ₗ[ℂ] U n)
        (e.symm ((i b) c * (i n) a))) = _
    rw [LieSubalgebra.mulEquiv_symm_mul]
    simp
  refine ⟨L, ?_, ?_⟩
  · intro c a
    obtain ⟨t, rfl⟩ := e.surjective a
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul d v =>
        change L ((i b) c * ((i b) d * (i n) v)) = χ c • L ((i b) d * (i n) v)
        rw [← mul_assoc, ← map_mul, hp, hp, map_mul, mul_smul]
    | add x y hx hy => simp [mul_add, hx, hy, smul_add]
  · intro a
    simpa only [map_one, one_mul, one_smul] using hp 1 a

private theorem enveloping_power_ne_zero {l : Type*} [LieRing l] [LieAlgebra ℂ l]
    (x : l) (hx : x ≠ 0) (m : ℕ) : (ι x) ^ m ≠ 0 := by
  classical
  have hli : LinearIndepOn ℂ id ({x} : Set l) :=
    (linearIndepOn_singleton_iff ℂ).mpr hx
  let j : hli.extend (Set.subset_univ _) := ⟨x, hli.subset_extend _ (by simp)⟩
  let b := Module.Basis.extend hli
  let : LinearOrder (hli.extend (Set.subset_univ _)) := IsWellOrder.linearOrder WellOrderingRel
  have he : b j = x := Module.Basis.extend_apply_self hli j
  rw [← he, ← b.pbwBasis_single]
  exact b.pbwBasis.ne_zero _

private theorem cartan_evaluation_mul_of_positive_congruence
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (h p : LieSubalgebra ℂ g) (χh : h →ₗ⁅ℂ⁆ ℂ) (L : U g →ₗ[ℂ] V)
    (hLh : ∀ (T : h) a, L (ι (T : g) * a) = χh T • L a)
    (hLp : ∀ (X : p) a, L (ι (X : g) * a) = 0)
    (z : U g) (u : U h)
    (hz : z - (i h) u ∈ Submodule.span ℂ {a : U g | ∃ (X : p) (v : U g), a = ι (X : g) * v})
    (a : U g) : L (z * a) = (ev χh) u • L a := by
  let A : U g →ₐ[ℂ] Module.End ℂ (U g) := Algebra.lsmul ℂ ℂ (U g)
  let d : g →ₗ⁅ℂ⁆ Module.End ℂ (U g) := A.toLieHom.comp ι
  have he : (ev d) = A := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    exact UniversalEnvelopingAlgebra.lift_ι_apply ℂ d X
  have hval := enveloping_evaluation_of_positive_congruence h p d L χh
    (fun X a ↦ hLp X a) (fun T a ↦ hLh T a) z u hz a
  rw [he] at hval
  exact hval

/-- For one simple reflection, the two Cartan evaluations agree at the
integral parameters where the negative simple-root power is singular. The
subspace S is the sum of the other positive root spaces, and its bracket
with the negative simple root vector stays in S. -/
theorem rankOne_cartan_evaluations_eq_of_integral
    (h p b n : LieSubalgebra ℂ g) (hb : h ≤ b) (hp : p ≤ b)
    (hc : IsCompl b.toSubmodule n.toSubmodule)
    (H : h) (E : p) (F : n) (hF : F ≠ 0)
    (α : h →ₗ[ℂ] ℂ) (hα : α H = 2)
    (hFE : ⁅(F : g), (E : g)⁆ = -(H : g))
    (hFT : ∀ T : h, ⁅(F : g), (T : g)⁆ = α T • (F : g))
    (S : Submodule ℂ g) (hS : S ≤ p.toSubmodule)
    (hspan : p.toSubmodule ≤ ℂ ∙ (E : g) ⊔ S)
    (hFS : ∀ X ∈ S, ⁅(F : g), X⁆ ∈ S)
    (χh χh' : h →ₗ⁅ℂ⁆ ℂ) (κ : b →ₗ⁅ℂ⁆ ℂ)
    (hκh : ∀ T : h, κ ⟨T, hb T.property⟩ = χh T)
    (hκp : ∀ X : p, κ ⟨X, hp X.property⟩ = 0)
    (m : ℕ) (hχh : χh H = -(m : ℂ))
    (hχh' : ∀ T : h, χh' T = χh T + ((m + 1 : ℕ) : ℂ) * α T)
    (z : Subalgebra.center ℂ (U g)) (u : U h)
    (hz : (z : U g) - (i h) u ∈
      Submodule.span ℂ {a : U g | ∃ (X : p) (v : U g), a = ι (X : g) * v}) :
    (ev χh) u = (ev χh') u := by
  obtain ⟨L, hL, hLn⟩ := exists_enveloping_projection_of_left_character b n hc (ev κ)
  have hLh (T : h) (a : U g) : L (ι (T : g) * a) = χh T • L a := by
    simpa only [TauCeti.UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl,
      UniversalEnvelopingAlgebra.lift_ι_apply, hκh] using hL (ι (⟨T, hb T.property⟩ : b)) a
  have hLp (X : p) (a : U g) : L (ι (X : g) * a) = 0 := by
    simpa only [TauCeti.UniversalEnvelopingAlgebra.map_ι, LieSubalgebra.coe_incl,
      UniversalEnvelopingAlgebra.lift_ι_apply, hκp, zero_smul] using
        hL (ι (⟨X, hp X.property⟩ : b)) a
  let f : U g := ι (F : g)
  let Lk (k : ℕ) : U g →ₗ[ℂ] U n := L.comp (LinearMap.mulLeft ℂ (f ^ k))
  have hzero (a : U g) : Lk 0 a = L a := by simp [Lk]
  have hstep (k : ℕ) (a : U g) : Lk (k + 1) a = Lk k (f * a) := by
    simp [Lk, pow_succ]
  have hcomm (X : g) : f * ι X = ι X * f + ι ⁅(F : g), X⁆ := by
    have he := mul_sub_mul_eq_map_ι_lie (AlgHom.id ℂ (U g)) (F : g) X
    exact sub_eq_iff_eq_add'.mp (by simpa only [AlgHom.id_apply, f] using he)
  have hcartan (k : ℕ) (T : h) (a : U g) :
      Lk k (ι (T : g) * a) = (χh T + (k : ℂ) * α T) • Lk k a := by
    induction k generalizing a with
    | zero => simpa only [hzero, Nat.cast_zero, zero_mul, add_zero] using hLh T a
    | succ k ih =>
        calc
          Lk (k + 1) (ι (T : g) * a) =
              Lk k (ι (T : g) * (f * a)) + α T • Lk k (f * a) := by
                rw [hstep, ← mul_assoc, hcomm, hFT, map_smul, add_mul, smul_mul_assoc,
                  map_add, map_smul, mul_assoc]
          _ = (χh T + ((k + 1 : ℕ) : ℂ) * α T) • Lk (k + 1) a := by
                rw [ih, ← add_smul, ← hstep]
                congr 1
                push_cast
                ring
  have hkillS (k : ℕ) (X : g) (hX : X ∈ S) (a : U g) :
      Lk k (ι X * a) = 0 := by
    induction k generalizing X a with
    | zero => simpa only [hzero] using hLp ⟨X, hS hX⟩ a
    | succ k ih =>
        rw [hstep, ← mul_assoc, hcomm, add_mul, map_add, mul_assoc,
          ih X hX, ih _ (hFS X hX), add_zero]
  have hrec (k : ℕ) (a : U g) :
      Lk (k + 1) (ι (E : g) * a) =
        (-((k + 1 : ℕ) : ℂ) * (χh H + (k : ℂ))) • Lk k a := by
    have hEF (j : ℕ) (v : U g) :
        Lk (j + 1) (ι (E : g) * v) =
          Lk j (ι (E : g) * (f * v)) - Lk j (ι (H : g) * v) := by
      rw [hstep, ← mul_assoc, hcomm, hFE, map_neg, add_mul, neg_mul, map_add, map_neg,
        mul_assoc, sub_eq_add_neg]
    induction k generalizing a with
    | zero =>
        rw [hEF, hzero, hLp E, zero_sub, hcartan, Nat.cast_zero, zero_mul, add_zero]
        simp
    | succ k ih =>
        rw [hEF, ih, hcartan, hα, ← hstep, ← sub_smul]
        congr 1
        push_cast
        ring
  have hkillE (a : U g) : Lk (m + 1) (ι (E : g) * a) = 0 := by
    rw [hrec, hχh, neg_add_cancel, mul_zero, zero_smul]
  have hkill (X : p) (a : U g) : Lk (m + 1) (ι (X : g) * a) = 0 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp (hspan X.property)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [← hxy, map_add, map_smul, add_mul, smul_mul_assoc, map_add, map_smul,
      hkillE, hkillS _ _ hy, smul_zero, add_zero]
  have hnonzero : L (f ^ (m + 1)) ≠ 0 := by
    have hpower : (i n) ((ι F) ^ (m + 1)) = f ^ (m + 1) := by
      rw [map_pow, TauCeti.UniversalEnvelopingAlgebra.map_ι]
      rfl
    rw [← hpower, hLn]
    exact enveloping_power_ne_zero F hF _
  have ha := cartan_evaluation_mul_of_positive_congruence h p χh L hLh hLp
    (z : U g) u hz (f ^ (m + 1))
  have hb' := cartan_evaluation_mul_of_positive_congruence h p χh' (Lk (m + 1))
    (fun T a ↦ by rw [hcartan, hχh']) hkill (z : U g) u hz 1
  have hcentral := Subalgebra.mem_center_iff.mp z.property (f ^ (m + 1))
  have hscalar : (ev χh) u • L (f ^ (m + 1)) = (ev χh') u • L (f ^ (m + 1)) := by
    rw [← ha, ← hcentral]
    simpa only [Lk, LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_one] using hb'
  exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, hscalar, sub_self] :
    ((ev χh) u - (ev χh') u) • L (f ^ (m + 1)) = 0)).resolve_right hnonzero)


/-- Equality of Cartan evaluations at the nonpositive integral values of
one coroot implies equality under the corresponding affine reflection
at every complex value of that coroot. -/
theorem cartan_evaluations_eq_of_affine_reflection
    {h : Type*} [LieRing h] [LieAlgebra ℂ h] [IsLieAbelian h]
    (H : h) (α : h →ₗ[ℂ] ℂ) (hα : α H = 2)
    (u : UniversalEnvelopingAlgebra ℂ h)
    (hint : ∀ (m : ℕ) (χ ψ : h →ₗ⁅ℂ⁆ ℂ),
      χ H = -(m : ℂ) →
      (∀ T : h, ψ T = χ T + ((m + 1 : ℕ) : ℂ) * α T) →
      UniversalEnvelopingAlgebra.lift ℂ χ u = UniversalEnvelopingAlgebra.lift ℂ ψ u)
    (χ ψ : h →ₗ⁅ℂ⁆ ℂ)
    (hψ : ∀ T : h, ψ T = χ T + (1 - χ H) * α T) :
    UniversalEnvelopingAlgebra.lift ℂ χ u = UniversalEnvelopingAlgebra.lift ℂ ψ u := by
  let χ₀ : h →ₗ[ℂ] ℂ := χ.toLinearMap - (χ H / 2) • α
  let C : ℂ →ₐ[ℂ] Polynomial ℂ := Algebra.ofId ℂ (Polynomial ℂ)
  let half : ℂ := 1 / 2
  let line (P : Polynomial ℂ) : h →ₗ⁅ℂ⁆ Polynomial ℂ :=
    { toLinearMap := C.toLinearMap.comp χ₀ + α.smulRight P
      map_lie' := by
        intro S T
        simp [trivial_lie_zero, LieRing.of_associative_ring_bracket, mul_comm] }
  let P := line (half • Polynomial.X)
  let Q := line (1 - half • Polynomial.X)
  let specialize (t : ℂ) (f : h →ₗ⁅ℂ⁆ Polynomial ℂ) : h →ₗ⁅ℂ⁆ ℂ :=
    (Polynomial.aeval t).toLieHom.comp f
  have hbase (T : h) : χ₀ T = χ T - (χ H / 2) * α T := rfl
  have hP (t : ℂ) (T : h) : specialize t P T = χ₀ T + α T * (t / 2) := by
    change Polynomial.aeval t (algebraMap ℂ (Polynomial ℂ) (χ₀ T) + α T • (half • Polynomial.X)) = _
    simp only [map_add, map_smul, AlgHom.commutes,
      Polynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, half]
    ring
  have hQ (t : ℂ) (T : h) : specialize t Q T = χ₀ T + α T * (1 - t / 2) := by
    change Polynomial.aeval t
      (algebraMap ℂ (Polynomial ℂ) (χ₀ T) + α T • (1 - half • Polynomial.X)) = _
    simp only [map_add, map_sub, map_smul, map_one, AlgHom.commutes,
      Polynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, half]
    ring
  have hPH (t : ℂ) : specialize t P H = t := by
    rw [hP, hbase, hα]
    ring
  have hQP (t : ℂ) (T : h) :
      specialize t Q T = specialize t P T + (1 - t) * α T := by
    rw [hQ, hP]
    ring
  have hLift (t : ℂ) (f : h →ₗ⁅ℂ⁆ Polynomial ℂ) :
      (Polynomial.aeval t).comp (UniversalEnvelopingAlgebra.lift ℂ f) =
        UniversalEnvelopingAlgebra.lift ℂ (specialize t f) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro T
    change Polynomial.aeval t (UniversalEnvelopingAlgebra.lift ℂ f
      (UniversalEnvelopingAlgebra.ι ℂ T)) =
        UniversalEnvelopingAlgebra.lift ℂ (specialize t f) (UniversalEnvelopingAlgebra.ι ℂ T)
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  have heval (t : ℂ) (f : h →ₗ⁅ℂ⁆ Polynomial ℂ) :
      Polynomial.eval t (UniversalEnvelopingAlgebra.lift ℂ f u) =
        UniversalEnvelopingAlgebra.lift ℂ (specialize t f) u :=
    AlgHom.congr_fun (hLift t f) u
  have hinj : Function.Injective (fun m : ℕ ↦ -(m : ℂ)) :=
    neg_injective.comp Nat.cast_injective
  have hpq : UniversalEnvelopingAlgebra.lift ℂ P u = UniversalEnvelopingAlgebra.lift ℂ Q u := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro t ⟨m, rfl⟩
    change Polynomial.eval (-(m : ℂ)) (UniversalEnvelopingAlgebra.lift ℂ P u) =
      Polynomial.eval (-(m : ℂ)) (UniversalEnvelopingAlgebra.lift ℂ Q u)
    rw [heval, heval]
    apply hint m _ _ (hPH _)
    intro T
    rw [hQP]
    push_cast
    ring
  have hc : specialize (χ H) P = χ := by
    apply LieHom.ext
    intro T
    rw [hP, hbase]
    ring
  have hd : specialize (χ H) Q = ψ := by
    apply LieHom.ext
    intro T
    rw [hQP, hc, hψ]
  have hr := congrArg (Polynomial.eval (χ H)) hpq
  rwa [heval, heval, hc, hd] at hr



end ClassicalFPP.SectionFour
