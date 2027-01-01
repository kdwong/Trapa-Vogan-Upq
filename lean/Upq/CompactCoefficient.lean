import Upq.CompactCyclicForm

/-! # The matrix coefficient of a compact intertwiner -/

noncomputable section
open Submodule
open scoped ComplexConjugate
namespace Upq.Compact
open Split
variable {p q : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {E : Action p q V} {F : Action p q W} {μ ν : Dominant p q} {B : Sesqui V}
  {x y : V}

theorem Adjoint.coefficient {H : Sesqui W} (hr : Rational E) (hb : Adjoint E B)
    (hh : Adjoint F H) (hx : x ∈ highest E μ) (h1 : B x x = 1)
    {L M : V →ₗ[ℂ] W} (hl : Intertwines E F L) (hm : Intertwines E F M)
    {u v : V} (hu : u ∈ cyclicSpan E x) (hv : v ∈ cyclicSpan E x) :
    H (L u) (M v) = H (L x) (M x) * B u v := by
  let A : Sesqui V := ((H.comp L).compl₂ M) - H (L x) (M x) • B
  have ha (u v) : A u v = H (L u) (M v) - H (L x) (M x) * B u v := rfl
  have had : Adjoint E A := by
    intro i j h a b
    rw [ha,ha,hl ⟨(i,j),h⟩,hm ⟨(j,i),h.symm⟩,hh i j h,hb i j h]
  exact sub_eq_zero.mp (had.orthogonal hr hx (y := x) (by rw [ha,h1,mul_one,sub_self]) u hu v hv)

theorem Intertwines.equal_on {L M : V →ₗ[ℂ] W} (hl : Intertwines E F L)
    (hm : Intertwines E F M) (he : L x = M x) {v : V} (hv : v ∈ cyclicSpan E x) :
    L v = M v := by
  have hs : Stable E (LinearMap.ker (L-M)) := by
    intro i j h w hw
    have e : L w = M w := sub_eq_zero.mp (LinearMap.mem_ker.mp hw)
    rw [LinearMap.mem_ker,LinearMap.sub_apply,hl ⟨(i,j),h⟩,hm ⟨(i,j),h⟩,e,sub_self]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp
    (cyclicSpan_le hs (LinearMap.mem_ker.mpr (sub_eq_zero.mpr he)) hv))

/- The orthogonal projection onto the submodule of one highest
vector, written using an orthonormal basis of that submodule. -/
namespace Projection

variable {n : ℕ} (b : Sesqui.Frame B (cyclicSpan E x) n)

def proj : Module.End ℂ V := ∑ i, (B (b.e i)).smulRight (b.e i)

theorem apply (v : V) : proj b v = ∑ i, B (b.e i) v • b.e i := by
  simp only [proj,LinearMap.sum_apply,LinearMap.smulRight_apply]

theorem mem (v : V) : proj b v ∈ cyclicSpan E x := by
  rw [apply]
  exact sum_mem fun i _ ↦ smul_mem _ _ (b.mem i)

theorem self {v : V} (h : v ∈ cyclicSpan E x) : proj b v = v :=
  (apply b v).trans (b.expand v h)

theorem pair (u : V) (hu : u ∈ cyclicSpan E x) (v : V) :
    B u (proj b v) = B u v := by
  have hi (i) : B (b.e i) (proj b v) = B (b.e i) v := by
    rw [apply,map_sum]
    simp [b.ortho]
  rw [← b.expand u hu]
  simp only [map_sum,LinearMap.sum_apply,map_smulₛₗ,LinearMap.smul_apply,hi]

theorem equivariant (hr : Rational E) (ha : Adjoint E B) :
    Intertwines E E (proj b) := by
  rintro ⟨⟨i,j⟩,h⟩ v
  change proj b (E i j v) = E i j (proj b v)
  have hs := cyclicSpan_stable hr x
  conv_rhs => rw [← self b (hs i j h _ (mem b v))]
  rw [apply,apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← ha j i h.symm,← ha j i h.symm,pair b _ (hs j i h.symm _ (b.mem k))]

end Projection
end Upq.Compact
end
