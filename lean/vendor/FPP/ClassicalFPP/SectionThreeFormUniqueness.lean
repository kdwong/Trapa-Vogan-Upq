import ClassicalFPP.SectionThreeReordering
import ClassicalFPP.DeformationEnvelopingSpan

noncomputable section

open scoped ComplexConjugate

namespace ClassicalFPP.SectionThree

variable {A U V V' : Type*} [Ring A] [Algebra ℂ A]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup V'] [Module ℂ V']

/-- Invariance determines a sesquilinear form from its rows on a
subspace whose enveloping translates span the module. -/
theorem form_eq_of_enveloping_generation
    (π : A →ₐ[ℂ] Module.End ℂ V) (dagger : A → A) (j : U →ₗ[ℂ] V)
    (hgen : Submodule.span ℂ (Set.range fun d : A × U ↦ π d.1 (j d.2)) = ⊤)
    (H H' : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hAdj : ∀ D x y, H (π D x) y = H x (π (dagger D) y))
    (hAdj' : ∀ D x y, H' (π D x) y = H' x (π (dagger D) y))
    (hbase : ∀ u y, H (j u) y = H' (j u) y) : H = H' := by
  ext x y
  have hx : x ∈ Submodule.span ℂ (Set.range fun d : A × U ↦ π d.1 (j d.2)) := by
    rw [hgen]
    trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨⟨D, u⟩, rfl⟩ := hx
      rw [hAdj, hAdj', hbase]
  | zero => simp
  | add x z _ _ hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | smul c x _ hx => simp only [map_smulₛₗ, LinearMap.smul_apply, hx]

private theorem form_conj_swap_on_enveloping_span
    (π : A →ₐ[ℂ] Module.End ℂ V) (dagger : A → A) (hdagger : Function.Involutive dagger)
    (j : U →ₗ[ℂ] V) (P : V →ₗ[ℂ] U) (hP : ∀ u, P (j u) = u)
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hAdj : ∀ D x y, H (π D x) y = H x (π (dagger D) y))
    (horth : ∀ x y, H (j (P x)) y = H x (j (P y)))
    (b : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hb : b.IsSymm)
    (hnorm : ∀ u v, H (j u) (j v) = b u v)
    (x y : V) (hx : x ∈ Submodule.span ℂ (Set.range fun d : A × U ↦ π d.1 (j d.2))) :
    conj (H x y) = H y x := by
  have hrow (u : U) (y : V) : conj (H (j u) y) = H y (j u) := by
    have hleft := horth (j u) y
    have hright := horth y (j u)
    rw [hP] at hleft hright
    rw [hleft, ← hright, hnorm, hnorm]
    exact hb.eq u (P y)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨D, u⟩, rfl⟩ := hx
    rw [hAdj, hrow, hAdj, hdagger]
  | zero => simp
  | add x z _ _ hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | smul c x _ hx =>
    simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, map_mul, starRingEnd_self_apply,
      RingHom.id_apply, hx]

/-- An invariant form normalized on a compact type is Hermitian when the
type generates the module modulo a subspace of the left radical. -/
theorem form_isSymm_of_enveloping_generation_mod_radical
    (π : A →ₐ[ℂ] Module.End ℂ V) (dagger : A → A) (hdagger : Function.Involutive dagger)
    (j : U →ₗ[ℂ] V) (P : V →ₗ[ℂ] U) (hP : ∀ u, P (j u) = u)
    (R : Submodule ℂ V)
    (hgen : Submodule.span ℂ (Set.range fun d : A × U ↦ π d.1 (j d.2)) ⊔ R = ⊤)
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hR : ∀ r ∈ R, ∀ y, H r y = 0)
    (hAdj : ∀ D x y, H (π D x) y = H x (π (dagger D) y))
    (horth : ∀ x y, H (j (P x)) y = H x (j (P y)))
    (b : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hb : b.IsSymm)
    (hnorm : ∀ u v, H (j u) (j v) = b u v) : H.IsSymm := by
  let S := Submodule.span ℂ (Set.range fun d : A × U ↦ π d.1 (j d.2))
  have hsum (v : V) : v ∈ S ⊔ R := hgen ▸ Submodule.mem_top
  have hswap (x y : V) (hx : x ∈ S) : conj (H x y) = H y x :=
    form_conj_swap_on_enveloping_span π dagger hdagger j P hP H hAdj horth b hb hnorm x y hx
  have hright (r : V) (hr : r ∈ R) (y : V) : H y r = 0 := by
    obtain ⟨v, hv, s, hs, rfl⟩ := Submodule.mem_sup.mp (hsum y)
    have hzero : H v r = 0 := by
      apply (starRingEnd ℂ).injective
      simpa only [map_zero] using (hswap v r hv).trans (hR r hr v)
    rw [map_add, LinearMap.add_apply, hzero, hR s hs r, add_zero]
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨v, hv, r, hr, rfl⟩ := Submodule.mem_sup.mp (hsum x)
  rw [map_add H, LinearMap.add_apply, hR r hr y, add_zero, map_add, hright r hr y, add_zero]
  exact hswap v y hv

/-- The case where the normalized compact type generates the entire module. -/
theorem form_isSymm_of_enveloping_generation
    (π : A →ₐ[ℂ] Module.End ℂ V) (dagger : A → A) (hdagger : Function.Involutive dagger)
    (j : U →ₗ[ℂ] V) (P : V →ₗ[ℂ] U) (hP : ∀ u, P (j u) = u)
    (hgen : Submodule.span ℂ (Set.range fun d : A × U ↦ π d.1 (j d.2)) = ⊤)
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hAdj : ∀ D x y, H (π D x) y = H x (π (dagger D) y))
    (horth : ∀ x y, H (j (P x)) y = H x (j (P y)))
    (b : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (hb : b.IsSymm)
    (hnorm : ∀ u v, H (j u) (j v) = b u v) : H.IsSymm :=
  ⟨fun x y ↦ form_conj_swap_on_enveloping_span π dagger hdagger j P hP H hAdj horth b hb hnorm
    x y (hgen ▸ Submodule.mem_top)⟩

/-- If the full compact type generates the source and its projection
vanishes on the kernel of the quotient, the invariant form annihilates
that kernel in both variables. -/
theorem quotient_kernel_le_radical_of_enveloping_generation
    (π : A →ₐ[ℂ] Module.End ℂ V) (π' : A →ₐ[ℂ] Module.End ℂ V')
    (dagger : A → A) (j : U →ₗ[ℂ] V) (p : V →ₗ[ℂ] U)
    (hp : ∀ u, p (j u) = u)
    (hgen : Submodule.span ℂ (Set.range fun d : A × U ↦ π d.1 (j d.2)) = ⊤)
    (q : V →ₗ[ℂ] V') (hq : ∀ D x, q (π D x) = π' D (q x))
    (hker : ∀ x, q x = 0 → p x = 0)
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hAdj : ∀ D x y, H (π D x) y = H x (π (dagger D) y))
    (horth : ∀ x y, H (j (p x)) y = H x (j (p y)))
    (hs : H.IsSymm) :
    ∀ x, q x = 0 → ∀ y, H x y = 0 := by
  intro x hx y
  have hy : y ∈ Submodule.span ℂ (Set.range fun d : A × U ↦ π d.1 (j d.2)) :=
    hgen ▸ Submodule.mem_top
  have hright : H y x = 0 := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨D, u⟩, rfl⟩ := hy
      have hk : q (π (dagger D) x) = 0 := by rw [hq, hx, map_zero]
      have h := horth (j u) (π (dagger D) x)
      rw [hp, hker _ hk, map_zero, map_zero] at h
      rw [hAdj]
      exact h
    | zero => simp
    | add u v _ _ hu hv => simp only [map_add, LinearMap.add_apply, hu, hv, add_zero]
    | smul a u _ hu => simp only [map_smulₛₗ, LinearMap.smul_apply, hu, smul_zero]
  exact (hs.eq_iff.mpr (hright : H y x = 0))

/-- A sorting map preserving the normalized lowest type and
its compact projection preserves the forms on the generated modules.
The congruence follows from invariance; it is not assumed. -/
theorem normalized_form_congruence_of_enveloping_generation
    (π : A →ₐ[ℂ] Module.End ℂ V) (π' : A →ₐ[ℂ] Module.End ℂ V')
    (dagger : A → A) (j : U →ₗ[ℂ] V) (j' : U →ₗ[ℂ] V')
    (hgen : Submodule.span ℂ (Set.range fun d : A × U ↦ π' d.1 (j' d.2)) = ⊤)
    (R : V' →ₗ[ℂ] V)
    (hR : ∀ D x, R (π' D x) = π D (R x)) (hRj : ∀ u, R (j' u) = j u)
    (P : V →ₗ[ℂ] U) (P' : V' →ₗ[ℂ] U)
    (hPj : ∀ u, P (j u) = u) (hPj' : ∀ u, P' (j' u) = u)
    (hPR : ∀ x, P (R x) = P' x)
    (b : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ)
    (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (H' : V' →ₗ⋆[ℂ] V' →ₗ[ℂ] ℂ)
    (hAdj : ∀ D x y, H (π D x) y = H x (π (dagger D) y))
    (hAdj' : ∀ D x y, H' (π' D x) y = H' x (π' (dagger D) y))
    (horth : ∀ x y, H (j (P x)) y = H x (j (P y)))
    (horth' : ∀ x y, H' (j' (P' x)) y = H' x (j' (P' y)))
    (hnorm : ∀ u v, H (j u) (j v) = b u v)
    (hnorm' : ∀ u v, H' (j' u) (j' v) = b u v) :
    ∀ x y, H' x y = H (R x) (R y) := by
  let B : V' →ₗ⋆[ℂ] V' →ₗ[ℂ] ℂ := (H.comp R).compl₂ R
  have hBAdj (D : A) (x y : V') :
      B (π' D x) y = B x (π' (dagger D) y) := by
    change H (R (π' D x)) (R y) = H (R x) (R (π' (dagger D) y))
    rw [hR, hR, hAdj]
  have hbase (u : U) (y : V) : H (j u) y = b u (P y) := by
    have he := horth (j u) y
    rw [hPj] at he
    exact he.trans (hnorm u (P y))
  have hbase' (u : U) (y : V') : H' (j' u) y = b u (P' y) := by
    have he := horth' (j' u) y
    rw [hPj'] at he
    exact he.trans (hnorm' u (P' y))
  have he : H' = B := form_eq_of_enveloping_generation π' dagger j' hgen H' B hAdj' hBAdj
    (fun u y ↦ by
      change H' (j' u) y = H (R (j' u)) (R y)
      rw [hRj, hbase, hbase', hPR])
  intro x y
  exact congrArg (fun F : V' →ₗ⋆[ℂ] V' →ₗ[ℂ] ℂ ↦ F x y) he

/-- Lemma 3.11 on the modules generated by the normalized lowest type.
At every parameter where the sorting equivalence is defined, including
simultaneous equalities, the independently specified quotients have the
same dimension and the same positive and negative indices. -/
theorem selected_quotient_indices_of_generated_sorting
    {J J' : Type*} [AddCommGroup J] [Module ℂ J]
    [AddCommGroup J'] [Module ℂ J']
    [Module ℝ J] [IsScalarTower ℝ ℂ J] [Module ℝ J'] [IsScalarTower ℝ ℂ J']
    (π : A →ₐ[ℂ] Module.End ℂ V) (π' : A →ₐ[ℂ] Module.End ℂ V')
    (dagger : A → A) (j : U →ₗ[ℂ] V) (j' : U →ₗ[ℂ] V')
    (hgen : Submodule.span ℂ (Set.range fun d : A × U ↦ π' d.1 (j' d.2)) = ⊤)
    (R : V' ≃ₗ[ℂ] V)
    (hR : ∀ D x, R (π' D x) = π D (R x)) (hRj : ∀ u, R (j' u) = j u)
    (P : V →ₗ[ℂ] U) (P' : V' →ₗ[ℂ] U)
    (hPj : ∀ u, P (j u) = u) (hPj' : ∀ u, P' (j' u) = u)
    (hPR : ∀ x, P (R x) = P' x)
    (b : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ)
    (h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (h' : V' →ₗ⋆[ℂ] V' →ₗ[ℂ] ℂ)
    (hAdj : ∀ D x y, h (π D x) y = h x (π (dagger D) y))
    (hAdj' : ∀ D x y, h' (π' D x) y = h' x (π' (dagger D) y))
    (horth : ∀ x y, h (j (P x)) y = h x (j (P y)))
    (horth' : ∀ x y, h' (j' (P' x)) y = h' x (j' (P' y)))
    (hnorm : ∀ u v, h (j u) (j v) = b u v)
    (hnorm' : ∀ u v, h' (j' u) (j' v) = b u v)
    (q : V →ₗ[ℂ] J) (q' : V' →ₗ[ℂ] J')
    (hq : Function.Surjective q) (hq' : Function.Surjective q')
    (H : J →ₗ⋆[ℂ] J →ₗ[ℂ] ℂ) (H' : J' →ₗ⋆[ℂ] J' →ₗ[ℂ] ℂ)
    (hH : H.SeparatingLeft) (hH' : H'.SeparatingLeft)
    (hpull : ∀ x y, h x y = H (q x) (q y))
    (hpull' : ∀ x y, h' x y = H' (q' x) (q' y)) :
    let Q := (hermitianRealPart H).toQuadraticMap
    let Q' := (hermitianRealPart H').toQuadraticMap
    ∃ E : J' ≃ₗ[ℂ] J, (∀ x, E (q' x) = q (R x)) ∧
      (∀ x y, H' x y = H (E x) (E y)) ∧ Module.finrank ℂ J' = Module.finrank ℂ J ∧
      sigPos Q' = sigPos Q ∧ sigNeg Q' = sigNeg Q := by
  apply selected_quotient_indices_of_reordering R q q' hq hq' H H' hH hH'
  intro x y
  rw [← hpull', ← hpull]
  exact normalized_form_congruence_of_enveloping_generation π π' dagger j j' hgen
    R.toLinearMap hR hRj P P' hPj hPj' hPR b h h' hAdj hAdj' horth horth' hnorm hnorm' x y

end ClassicalFPP.SectionThree
