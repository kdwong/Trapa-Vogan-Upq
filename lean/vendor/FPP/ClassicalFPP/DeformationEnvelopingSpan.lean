import SharedGK.Modules.Basic
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.JointActionAlgebra
import TauCeti.Algebra.Lie.UniversalEnveloping.Basic

noncomputable section

open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups

namespace ClassicalFPP

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V U W : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

local notation "𝒰" => UniversalEnvelopingAlgebra ℂ L

/-- A nonzero compact-invariant seed generates an irreducible joint module under
the enveloping algebra. This is the generation step on the selected quotient. -/
theorem enveloping_seed_span_eq_top (ρ : Representation ℂ K V)
    (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V) [IsSimpleModule (jointActionAlgebra ρ σ) V]
    (a : K → L → L) (hc : ∀ k X v, ρ k (σ X v) = σ (a k X) (ρ k v))
    (j : U →ₗ[ℂ] V) (hj : ∃ u, j u ≠ 0) (hk : ∀ k u, ρ k (j u) ∈ j.range) :
    Submodule.span ℂ (Set.range fun d : 𝒰 × U ↦ lift ℂ σ d.1 (j d.2)) = ⊤ := by
  let F (d : 𝒰 × U) := lift ℂ σ d.1 (j d.2)
  let S := Submodule.span ℂ (Set.range F)
  have hS (D : 𝒰) (v : V) (hv : v ∈ S) : lift ℂ σ D v ∈ S := by
    have hle : S ≤ S.comap (lift ℂ σ D) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨d, rfl⟩
      exact Submodule.subset_span ⟨(D * d.1, d.2), by simp [F, map_mul, Module.End.mul_apply]⟩
    exact hle hv
  have hjS (u : U) : j u ∈ S := Submodule.subset_span ⟨(1, u), by simp [F]⟩
  have hLie (X : L) (v : V) (hv : v ∈ S) : σ X v ∈ S := by
    simpa only [lift_ι_apply] using hS (ι ℂ X) v hv
  have hact (k : K) (D : 𝒰) (v : V) (hv : ρ k v ∈ S) : ρ k (lift ℂ σ D v) ∈ S := by
    induction D using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v with
    | «ι» X => rw [lift_ι_apply, hc]; exact hLie _ _ hv
    | algebraMap c => simpa using S.smul_mem c hv
    | add D E hD hE => simpa using S.add_mem (hD v hv) (hE v hv)
    | mul D E hD hE => simpa only [map_mul, Module.End.mul_apply] using hD _ (hE v hv)
  have hK (k : K) : S ≤ S.comap (ρ k) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨d, rfl⟩
    obtain ⟨u, hu⟩ := hk k d.2
    exact hact k d.1 (j d.2) (hu ▸ hjS u)
  obtain ⟨S', hS'⟩ := (exists_jointActionSubmodule_iff ρ σ S).mpr ⟨fun k _ h ↦ hK k h, hLie⟩
  rcases eq_bot_or_eq_top S' with hbot | htop
  · obtain ⟨u, hu⟩ := hj
    have h := hjS u
    rw [← hS', hbot] at h
    exact False.elim (hu (by simpa using h))
  · change S = ⊤
    rw [← hS', htop]
    rfl

/-- The lifts of a compact type that survives in an irreducible quotient
generate the source modulo the kernel of the quotient map. -/
theorem enveloping_span_sup_ker_of_irreducible_quotient
    [AddCommGroup W] [Module ℂ W]
    (μ : Representation ℂ K U) (ρ : Representation ℂ K V) (κ : Representation ℂ K W)
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (σ : L →ₗ⁅ℂ⁆ Module.End ℂ W)
    [IsSimpleModule (jointActionAlgebra κ σ) W]
    (a : K → L → L) (hc : ∀ k X v, κ k (σ X v) = σ (a k X) (κ k v))
    (j : μ.IntertwiningMap ρ) (q : ρ.IntertwiningMap κ)
    (hq : ∀ X v, q (π X v) = σ X (q v)) (hj : ∃ u, q (j u) ≠ 0) :
    Submodule.span ℂ (Set.range fun d : 𝒰 × U ↦ lift ℂ π d.1 (j d.2)) ⊔
      q.toLinearMap.ker = ⊤ := by
  let j' := q.comp j
  have hlift (D : 𝒰) (v : V) : q (lift ℂ π D v) = lift ℂ σ D (q v) := by
    induction D using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v with
    | «ι» X => simpa only [lift_ι_apply] using hq X v
    | algebraMap c => simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one,
        LinearMap.smul_apply, Module.End.one_apply]
    | add D E hD hE => simp only [map_add, LinearMap.add_apply, hD, hE]
    | mul D E hD hE => simp only [map_mul, Module.End.mul_apply, hD, hE]
  let S := Submodule.span ℂ (Set.range fun d : 𝒰 × U ↦ lift ℂ π d.1 (j d.2))
  have hmap : S.map q.toLinearMap = ⊤ := by
    change (Submodule.span ℂ (Set.range fun d : 𝒰 × U ↦ lift ℂ π d.1 (j d.2))).map q.toLinearMap = ⊤
    rw [Submodule.map_span, ← Set.range_comp]
    change Submodule.span ℂ (Set.range fun d : 𝒰 × U ↦ q (lift ℂ π d.1 (j d.2))) = ⊤
    simp only [hlift]
    change Submodule.span ℂ (Set.range fun d : 𝒰 × U ↦ lift ℂ σ d.1 (j'.toLinearMap d.2)) = ⊤
    exact enveloping_seed_span_eq_top κ σ a hc j'.toLinearMap hj
      (fun k u ↦ ⟨μ k u, j'.isIntertwining _ _ k u⟩)
  apply top_unique
  intro v _
  obtain ⟨w, hw, he⟩ : q v ∈ S.map q.toLinearMap := hmap ▸ Submodule.mem_top
  refine Submodule.mem_sup.mpr ⟨w, hw, v - w, ?_, by rw [add_comm w, sub_add_cancel]⟩
  rw [LinearMap.mem_ker, map_sub, he]
  change q v - q v = 0
  exact sub_self _

/-- Projected enveloping translates span the detecting space over the reals.
The complex scalar can be absorbed into the seed vector. -/
theorem projected_enveloping_seed_span_eq_top [AddCommGroup W] [Module ℂ W]
    [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (ρ : Representation ℂ K V) (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    [IsSimpleModule (jointActionAlgebra ρ σ) V]
    (a : K → L → L) (hc : ∀ k X v, ρ k (σ X v) = σ (a k X) (ρ k v))
    (j : U →ₗ[ℂ] V) (hj : ∃ u, j u ≠ 0) (hk : ∀ k u, ρ k (j u) ∈ j.range)
    (P : V →ₗ[ℂ] W) (hP : Function.Surjective P) :
    Submodule.span ℝ (Set.range fun d : 𝒰 × U ↦ P (lift ℂ σ d.1 (j d.2))) = ⊤ := by
  let F (d : 𝒰 × U) := P (lift ℂ σ d.1 (j d.2))
  have h : Submodule.span ℂ (Set.range F) = ⊤ := by
    change Submodule.span ℂ (Set.range (P ∘ fun d : 𝒰 × U ↦ lift ℂ σ d.1 (j d.2))) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, enveloping_seed_span_eq_top ρ σ a hc j hj hk,
      Submodule.map_top, LinearMap.range_eq_top.mpr hP]
  let S := Submodule.span ℝ (Set.range F)
  let C : Submodule ℂ W := { S.toAddSubmonoid with
    smul_mem' := fun c x hx ↦ by
      refine Submodule.span_induction (p := fun v _ ↦ c • v ∈ S) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨⟨D, u⟩, rfl⟩
        exact Submodule.subset_span ⟨(D, c • u), by simp [F]⟩
      · simpa only [smul_zero] using S.zero_mem
      · intro x y _ _ hx hy
        rw [smul_add]
        exact S.add_mem hx hy
      · intro b x _ hx
        rw [smul_comm c b]
        exact S.smul_mem b hx }
  have hC : ⊤ ≤ C := h ▸ Submodule.span_le.mpr (fun _ hx ↦ Submodule.subset_span hx)
  exact top_unique fun x hx ↦ hC hx

end ClassicalFPP
