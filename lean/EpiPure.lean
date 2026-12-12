import EpiKernel
import EpiType

/-!
# Purity and the type of the common kernel
-/

noncomputable section
namespace OnePrime

theorem transfer_type {L M : Type} [AddCommGroup L] [AddCommGroup M]
    (τ : Profile) {x : L} {z : M} (e : ∀ q : ℕ, q.Prime → ∀ n : ℕ,
      (∃ y, (q^n) • y = x) ↔ (∃ w, (q^n) • w = z)) (h : HasType τ z) : HasType τ x := by
  refine ⟨fun q hq => ?_,?_⟩
  · simp_rw [e q hq]
    exact h.1 q hq
  · obtain ⟨N,hN⟩ := h.2
    exact ⟨N,fun q hq l n => (e q hq n).trans (hN q hq l n)⟩

variable {p : ℕ} [Fact p.Prime] {R : Budget p} {u : Key p} {G H : Reln}

theorem pure_kernel (h : model R u G →+ model R u H) (x : h.ker)
    {m : ℕ} (nz : m ≠ 0) :
    (∃ y : h.ker, m • y = x) ↔ (∃ z : model R u G, m • z = x.val) := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.val,rfl⟩
  · rintro ⟨z,hz⟩
    have s : m • h z = 0 := by
      rw [← map_nsmul,hz]
      exact x.property
    have zero := model_torsion_free R u H nz (h z) s
    exact ⟨⟨z,zero⟩,Subtype.ext hz⟩

theorem common_type {τ : Profile} (finite : τ p ≠ none)
    (x : common (prescribed τ p) u) (hx : x ≠ 0) : HasType τ x := by
  let F : Reln := fun _ _ => false
  have emb : Embeds F F id := ⟨Function.injective_id,fun _ _ => rfl⟩
  let h := send (prescribed τ p) u (respects_extend emb)
  let e : common (prescribed τ p) u ≃+ h.ker := uniformKernel _ _ emb
  have ne : (e x).val ≠ 0 := fun z => hx (e.injective (by rw [map_zero]; exact Subtype.ext z))
  refine transfer_type τ (z := (e x).val) ?_ (homogeneous finite _ ne)
  intro q hq n
  rw [← pure_kernel h (e x) (pow_ne_zero n hq.ne_zero)]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨e y,(map_nsmul e _ _).symm⟩
  · rintro ⟨y,hy⟩
    exact ⟨e.symm y,e.injective (by rw [map_nsmul,AddEquiv.apply_symm_apply,hy])⟩

end OnePrime

#print axioms OnePrime.pure_kernel
#print axioms OnePrime.common_type
