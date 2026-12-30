import ClassicalFPP.OppositeInducedGrading
import ClassicalFPP.TensorEnvelopingCentralPolynomial
import Mathlib.RingTheory.Finiteness.Subalgebra

noncomputable section

open LieAlgebra Langlands.RealCoveringGroups
open scoped Pointwise TensorProduct

namespace ClassicalFPP.ProperThetaStableParabolic

attribute [local instance 100] LieRing.ofAssociativeRing

universe a g v

variable {A₀ B : Type a} {g₀ : Type g} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} (Q : ProperThetaStableParabolic P B)

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

/-- The image of the nilradical in the ambient enveloping algebra. -/
def radicalEnvelopingGenerators : Submodule ℂ U :=
  (((ι : 𝔤 →ₗ⁅ℂ⁆ U).comp Q.u.incl).toLinearMap).range

/-- The span of nonempty nilradical products of length at most `n`. -/
def radicalEnvelopingPositive : ℕ → Submodule ℂ U
  | 0 => ⊥
  | n + 1 => Q.radicalEnvelopingGenerators ⊔
      Q.radicalEnvelopingGenerators * radicalEnvelopingPositive n

private theorem radicalEnvelopingGenerators_fg : Q.radicalEnvelopingGenerators.FG :=
  Module.Finite.iff_fg.mp (Module.Finite.range _)

instance radicalEnvelopingPositive_finite (n : ℕ) :
    Module.Finite ℂ (Q.radicalEnvelopingPositive n) := by
  apply Module.Finite.of_fg
  induction n with
  | zero => exact Submodule.fg_bot
  | succ n ih =>
    exact Q.radicalEnvelopingGenerators_fg.sup (Q.radicalEnvelopingGenerators_fg.mul ih)

omit [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] in
private theorem lie_mul_enveloping (x y z : U) :
    ⁅x, y * z⁆ = ⁅x, y⁆ * z + y * ⁅x, z⁆ := by
  simp only [Ring.lie_def]
  noncomm_ring

private theorem lie_radicalEnvelopingGenerators_mem
    (x : Q.l) {y : U} (hy : y ∈ Q.radicalEnvelopingGenerators) :
    ⁅ι (x : 𝔤), y⁆ ∈ Q.radicalEnvelopingGenerators := by
  obtain ⟨v, rfl⟩ := hy
  let v' := Q.radicalAction (LieSubalgebra.inclusion Q.levi_le_parabolic x) v
  refine ⟨v', ?_⟩
  change ι (v' : 𝔤) = ⁅ι (x : 𝔤), ι (v : 𝔤)⁆
  rw [← (ι : 𝔤 →ₗ⁅ℂ⁆ U).map_lie]
  exact congrArg (ι : 𝔤 →ₗ⁅ℂ⁆ U) (Q.radical_lie _ v)

theorem lie_radicalEnvelopingPositive_mem (n : ℕ)
    (x : Q.l) {y : U} (hy : y ∈ Q.radicalEnvelopingPositive n) :
    ⁅ι (x : 𝔤), y⁆ ∈ Q.radicalEnvelopingPositive n := by
  induction n generalizing y with
  | zero =>
    have h : y = 0 := hy
    simp [h, radicalEnvelopingPositive]
  | succ n ih =>
    let R := Q.radicalEnvelopingGenerators
    let S := Q.radicalEnvelopingPositive n
    have hproduct (v : U) (hv : v ∈ R * S) : ⁅ι (x : 𝔤), v⁆ ∈ R * S := by
      induction hv using Submodule.mul_induction_on' with
      | mem_mul_mem r hr s hs =>
        rw [lie_mul_enveloping]
        exact Submodule.add_mem _ (Submodule.mul_mem_mul (Q.lie_radicalEnvelopingGenerators_mem x hr) hs)
          (Submodule.mul_mem_mul hr (ih hs))
      | add r _ s _ hr hs =>
        rw [lie_add]
        exact Submodule.add_mem _ hr hs
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hy
    rw [lie_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Q.lie_radicalEnvelopingGenerators_mem x hu))
      (Submodule.mem_sup_right (hproduct v hv))

/-- The finite space of nonempty bounded-length nilradical products carries
the adjoint action of the Levi algebra. -/
def radicalEnvelopingPositiveAction (n : ℕ) :
    Q.l →ₗ⁅ℂ⁆ Module.End ℂ (Q.radicalEnvelopingPositive n) :=
  let F := (LieAlgebra.ad ℂ U).comp ((ι : 𝔤 →ₗ⁅ℂ⁆ U).comp Q.l.incl)
  { toFun := fun x ↦ (F x).restrict (fun _ hy ↦ Q.lie_radicalEnvelopingPositive_mem n x hy)
    map_add' := by
      intro x y
      apply LinearMap.ext
      intro w
      apply Subtype.ext
      exact LinearMap.congr_fun (F.map_add x y) w.val
    map_smul' := by
      intro c x
      apply LinearMap.ext
      intro w
      apply Subtype.ext
      exact LinearMap.congr_fun (F.map_smul c x) w.val
    map_lie' := by
      intro x y
      apply LinearMap.ext
      intro w
      apply Subtype.ext
      exact LinearMap.congr_fun (F.map_lie x y) w.val }

@[simp] theorem radicalEnvelopingPositiveAction_apply (n : ℕ)
    (x : Q.l) (y : Q.radicalEnvelopingPositive n) :
    ((Q.radicalEnvelopingPositiveAction n x y : Q.radicalEnvelopingPositive n) : U) =
      ⁅ι (x : 𝔤), (y : U)⁆ := rfl

/-- The Cartan weight of a word labelled by nilradical roots is the sum of its labels. -/
def radicalWordWeight (roots : List Q.RadicalRoot) : Module.Dual ℂ Q.C.h :=
  (roots.map fun α ↦ Q.C.rootSystem.root α.val).sum

private def radicalWeightVectors (n : ℕ) : Set U :=
  {y | y ∈ Q.radicalEnvelopingPositive n ∧
    ∃ roots : List Q.RadicalRoot, roots ≠ [] ∧ roots.length ≤ n ∧
      ∀ H : Q.C.h, ⁅ι (H : 𝔤), y⁆ = Q.radicalWordWeight roots H • y}

private theorem radicalEnvelopingGenerators_le_span_weights (n : ℕ) :
    Q.radicalEnvelopingGenerators ≤ Submodule.span ℂ (Q.radicalWeightVectors (n + 1)) := by
  let f := ((ι : 𝔤 →ₗ⁅ℂ⁆ U).comp Q.u.incl).toLinearMap
  let S : Set Q.u := {x | ∃ β : Module.Dual ℂ Q.C.h,
    0 < (β Q.grading).re ∧ (x : 𝔤) ∈ rootSpace Q.C.h (β : Q.C.h → ℂ)}
  have hS : ⊤ ≤ Submodule.span ℂ S :=
    ParabolicPBW.root_vectors_span_subalgebra Q.C.h Q.u {β | 0 < (β Q.grading).re} (by
      rw [Q.radical_eq_gradingPart, Q.gradingPart_eq_rootSum]
      rfl)
  have hf : Submodule.span ℂ S ≤ (Submodule.span ℂ (Q.radicalWeightVectors (n + 1))).comap f := by
    apply Submodule.span_le.mpr
    rintro x ⟨β, hβ, hx⟩
    by_cases hx₀ : (x : 𝔤) = 0
    · change ι (x : 𝔤) ∈ Submodule.span ℂ (Q.radicalWeightVectors (n + 1))
      rw [hx₀, map_zero]
      exact Submodule.zero_mem _
    have hb : rootSpace Q.C.h (β : Q.C.h → ℂ) ≠ ⊥ := by
      intro he
      rw [he, LieSubmodule.mem_bot] at hx
      exact hx₀ hx
    let w : LieModule.Weight ℂ Q.C.h 𝔤 := ⟨β, hb⟩
    have hw : w.IsNonZero := by
      intro he
      have ez : β Q.grading = 0 := congrFun he Q.grading
      simp [ez] at hβ
    let α : Q.RadicalRoot := ⟨⟨w, by simpa [LieSubalgebra.root] using hw⟩, hβ⟩
    apply Submodule.subset_span
    refine ⟨Submodule.mem_sup_left ⟨x, rfl⟩, [α], by simp, by simp, ?_⟩
    intro H
    have he : Q.radicalWordWeight [α] H = β H := by
      simp only [radicalWordWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rfl
    rw [he]
    change ⁅ι (H : 𝔤), ι (x : 𝔤)⁆ = β H • ι (x : 𝔤)
    have hb' : ⁅(H : 𝔤), (x : 𝔤)⁆ = β H • (x : 𝔤) :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hx H
    rw [← (ι : 𝔤 →ₗ⁅ℂ⁆ U).map_lie, hb', map_smul]
  rintro y ⟨x, rfl⟩
  exact hf (hS (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ Q.u)))

private theorem radicalEnvelopingPositive_eq_span_weights (n : ℕ) :
    Q.radicalEnvelopingPositive n = Submodule.span ℂ (Q.radicalWeightVectors n) := by
  apply le_antisymm _ (Submodule.span_le.mpr fun _ h ↦ h.1)
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    refine sup_le (Q.radicalEnvelopingGenerators_le_span_weights n) ?_
    have hR := Q.radicalEnvelopingGenerators_le_span_weights 0
    calc
      Q.radicalEnvelopingGenerators * Q.radicalEnvelopingPositive n ≤
          Submodule.span ℂ (Q.radicalWeightVectors 1) *
            Submodule.span ℂ (Q.radicalWeightVectors n) := mul_le_mul' hR ih
      _ = Submodule.span ℂ (Q.radicalWeightVectors 1 * Q.radicalWeightVectors n) :=
        Submodule.span_mul_span ℂ _ _
      _ ≤ Submodule.span ℂ (Q.radicalWeightVectors (n + 1)) := by
        apply Submodule.span_mono
        rintro y ⟨a, ⟨ha, α, ha₀, ha₁, hwa⟩, b, ⟨hb, β, hb₀, hbₙ, hwb⟩, rfl⟩
        have haR : a ∈ Q.radicalEnvelopingGenerators := by
          simpa only [radicalEnvelopingPositive, Submodule.mul_bot, sup_bot_eq] using ha
        refine ⟨Submodule.mem_sup_right (Submodule.mul_mem_mul haR hb),
          α ++ β, by simp [ha₀], ?_, ?_⟩
        · rw [List.length_append]
          omega
        · intro H
          have he :
              Q.radicalWordWeight (α ++ β) H = Q.radicalWordWeight α H + Q.radicalWordWeight β H := by
            simp [radicalWordWeight]
          rw [lie_mul_enveloping, hwa H, hwb H, smul_mul_assoc, mul_smul_comm, he, add_smul]

/-- A bounded nilradical piece has a simultaneous Cartan eigenbasis with
weights given by nonempty sums of nilradical roots. -/
theorem exists_radicalEnvelopingPositive_weight_basis (n : ℕ) :
    ∃ (I : Type g) (b : Module.Basis I ℂ (Q.radicalEnvelopingPositive n))
        (roots : I → List Q.RadicalRoot),
      ∀ i, roots i ≠ [] ∧ (roots i).length ≤ n ∧
        ∀ H : Q.C.h,
          Q.radicalEnvelopingPositiveAction n (LieSubalgebra.inclusion Q.cartan_le_levi H) (b i) =
            Q.radicalWordWeight (roots i) H • b i := by
  classical
  let S := Q.radicalEnvelopingPositive n
  let W : Set S := {x | (x : U) ∈ Q.radicalWeightVectors n}
  have hmap : S ≤ (Submodule.span ℂ W).map S.subtype := by
    refine (Q.radicalEnvelopingPositive_eq_span_weights n).trans_le ?_
    apply Submodule.span_le.mpr
    intro x hx
    exact ⟨⟨x, hx.1⟩, Submodule.subset_span hx, rfl⟩
  have hW : ⊤ ≤ Submodule.span ℂ W := by
    intro x _
    obtain ⟨y, hy, he⟩ := hmap x.property
    exact (Subtype.ext he : y = x) ▸ hy
  let I := ↥((linearIndepOn_empty ℂ (id : S → S)).extend (Set.empty_subset W))
  let b : Module.Basis I ℂ S := Module.Basis.ofSpan hW
  have hb (i : I) : (b i : U) ∈ Q.radicalWeightVectors n :=
    Module.Basis.ofSpan_subset hW (Set.mem_range_self i)
  have hr (i : I) := (hb i).2
  choose roots hne hn hweights using hr
  refine ⟨I, b, roots, fun i ↦ ⟨hne i, hn i, fun H ↦ ?_⟩⟩
  apply Subtype.ext
  exact hweights i H

section

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
  (σ : Q.l →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "M" => compactLieInducedModule Q.oppositeParabolic (σ.comp Q.oppositeLeviProjection)
local notation "j" => compactLieInducedGenerator Q.oppositeParabolic (σ.comp Q.oppositeLeviProjection)

/-- Multiplication of the bounded nilradical products on the inducing vectors. -/
def radicalEnvelopingPositiveToInduced (n : ℕ) :
    Q.radicalEnvelopingPositive n ⊗[ℂ] V →ₗ[ℂ] M :=
  TensorProduct.lift (((LinearMap.llcomp ℂ V M M).flip j).comp
    ((Algebra.lsmul ℂ ℂ M).toLinearMap.comp (Q.radicalEnvelopingPositive n).subtype))

@[simp] theorem radicalEnvelopingPositiveToInduced_tmul (n : ℕ)
    (a : Q.radicalEnvelopingPositive n) (v : V) :
    Q.radicalEnvelopingPositiveToInduced σ n (a ⊗ₜ[ℂ] v) = (a : U) • j v := rfl

/-- The tensor product of the adjoint Levi action with the inducing action. -/
def radicalEnvelopingPositiveTensorAction (n : ℕ) :
    Q.l →ₗ⁅ℂ⁆ Module.End ℂ (Q.radicalEnvelopingPositive n ⊗[ℂ] V) :=
  diagonalTensorLieAction (Q.radicalEnvelopingPositiveAction n) σ

theorem radicalEnvelopingPositiveTensorAction_tmul (n : ℕ) (x : Q.l)
    (a : Q.radicalEnvelopingPositive n) (v : V) :
    Q.radicalEnvelopingPositiveTensorAction σ n x (a ⊗ₜ[ℂ] v) =
      Q.radicalEnvelopingPositiveAction n x a ⊗ₜ[ℂ] v + a ⊗ₜ[ℂ] σ x v := by
  exact diagonalTensorLieAction_tmul (Q.radicalEnvelopingPositiveAction n) σ x a v

/-- The map from the tensor with the inducing module is Levi-equivariant. -/
theorem radicalEnvelopingPositiveToInduced_intertwines (n : ℕ) (x : Q.l)
    (p : Q.radicalEnvelopingPositive n ⊗[ℂ] V) :
    Q.radicalEnvelopingPositiveToInduced σ n (Q.radicalEnvelopingPositiveTensorAction σ n x p) =
      ι (x : 𝔤) • Q.radicalEnvelopingPositiveToInduced σ n p := by
  have L : Q.l ≤ Q.oppositeParabolic :=
    show Q.l.toSubmodule ≤ Q.l.toSubmodule ⊔ Q.oppositeRadical.toSubmodule from le_sup_left
  let x' := LieSubalgebra.inclusion L x
  have hgen (v : V) : ι (x : 𝔤) • j v = j (σ x v) := by
    have h := compactLieInducedGenerator_intertwines Q.oppositeParabolic
      (σ.comp Q.oppositeLeviProjection) x' v
    change ι (x : 𝔤) • j v = j (σ (Q.oppositeLeviProjection x') v) at h
    rw [Q.oppositeLeviProjection_apply x' x 0 (by simp [x'])] at h
    exact h
  induction p using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, map_add, smul_add, hp, hq]
  | tmul a v =>
    rw [Q.radicalEnvelopingPositiveTensorAction_tmul, map_add,
      Q.radicalEnvelopingPositiveToInduced_tmul, Q.radicalEnvelopingPositiveAction_apply,
      Q.radicalEnvelopingPositiveToInduced_tmul, Q.radicalEnvelopingPositiveToInduced_tmul,
      Ring.lie_def, sub_smul, mul_smul, mul_smul, hgen]
    abel

theorem radicalEnvelopingPositive_mono : Monotone Q.radicalEnvelopingPositive := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    exact sup_le_sup le_rfl (mul_le_mul' le_rfl ih)

private theorem radicalEnvelopingProduct_mem (xs : List Q.u) (h : xs ≠ []) :
    (xs.map fun x : Q.u ↦ ι (x : 𝔤)).prod ∈ Q.radicalEnvelopingPositive xs.length := by
  induction xs with
  | nil => exact (h rfl).elim
  | cons x xs ih =>
    have hx : ι (x : 𝔤) ∈ Q.radicalEnvelopingGenerators := ⟨x, rfl⟩
    cases xs with
    | nil =>
      simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        List.length_cons, List.length_nil] using
        (show ι (x : 𝔤) ∈ Q.radicalEnvelopingPositive 1 from Submodule.mem_sup_left hx)
    | cons y ys =>
      rw [List.map_cons, List.prod_cons, List.length_cons, radicalEnvelopingPositive]
      exact Submodule.mem_sup_right (Submodule.mul_mem_mul hx (ih (by simp)))

theorem radicalEnvelopingPositiveToInduced_range_mono :
    Monotone (fun n ↦ (Q.radicalEnvelopingPositiveToInduced σ n).range) := by
  intro n m h
  rintro _ ⟨p, rfl⟩
  let f := TensorProduct.map (Submodule.inclusion (Q.radicalEnvelopingPositive_mono h))
    (LinearMap.id : V →ₗ[ℂ] V)
  have hf : (Q.radicalEnvelopingPositiveToInduced σ m).comp f =
      Q.radicalEnvelopingPositiveToInduced σ n := by
    apply TensorProduct.ext'
    intro a v
    simp only [LinearMap.comp_apply, f, TensorProduct.map_tmul, LinearMap.id_apply,
      Q.radicalEnvelopingPositiveToInduced_tmul]
    rfl
  exact ⟨f p, LinearMap.congr_fun hf p⟩

/-- Every grading eigenvector outside the inducing eigenspace belongs to the
image of a bounded positive nilradical piece tensored with the inducing module. -/
theorem exists_radicalEnvelopingPositive_preimage_of_eigenvector
    (s : ℂ) (hs : ∀ v, σ Q.gradingInLevi v = s • v) (z : ℂ) (h : z ≠ s)
    (m : M) (he : ι (Q.grading : 𝔤) • m = z • m) :
    ∃ (n : ℕ) (p : Q.radicalEnvelopingPositive n ⊗[ℂ] V),
      Q.radicalEnvelopingPositiveToInduced σ n p = m := by
  classical
  obtain ⟨I, deg, E, hzero, _, _, hdiag, hwords⟩ := Q.exists_oppositeInducedGradingCoordinates σ s hs
  have hcoord : E m 0 = 0 := by
    have h₀ := congrArg (fun p ↦ E p 0) he
    rw [hdiag, hzero, add_zero, map_smul, Finsupp.smul_apply] at h₀
    by_contra hc
    exact h ((smul_left_injective ℂ hc) h₀).symm
  let F := fun n ↦ (Q.radicalEnvelopingPositiveToInduced σ n).range
  have hm : m ∈ ⨆ n, F n := by
    have he' : E.symm ((E m).sum fun a v ↦ Finsupp.single a v) = m := by
      rw [Finsupp.sum_single, E.symm_apply_apply]
    rw [← he', Finsupp.sum, map_sum]
    apply Submodule.sum_mem
    intro α hα
    have hα₀ : α ≠ 0 := by
      intro hi
      subst α
      exact (Finsupp.mem_support_iff.mp hα) hcoord
    obtain ⟨xs, hxs, hex⟩ := hwords α hα₀ (E m α)
    apply Submodule.mem_iSup_of_mem xs.length
    refine ⟨⟨_, Q.radicalEnvelopingProduct_mem xs hxs⟩ ⊗ₜ[ℂ] E m α, ?_⟩
    rw [Q.radicalEnvelopingPositiveToInduced_tmul]
    apply E.injective
    rw [E.apply_symm_apply]
    exact hex
  exact (Submodule.mem_iSup_of_directed F
    (Q.radicalEnvelopingPositiveToInduced_range_mono σ).directed_le).mp hm

end

end ClassicalFPP.ProperThetaStableParabolic
