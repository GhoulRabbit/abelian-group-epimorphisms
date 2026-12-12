import EpiPure
import EpiCodes
import EpiMonic

/-!
# Continuous reduction with a prescribed type and one fixed kernel

The inputs may be arbitrary binary relations on the naturals. In
particular they may be simple undirected graphs.
-/

noncomputable section
namespace OnePrime

theorem prescribed_reduction (τ : Profile) (p : ℕ) [Fact p.Prime] (finite : τ p ≠ none) :
    ∃ u : Key p, let R := prescribed τ p
      Continuous (code R u) ∧ Function.Injective (code R u) ∧
      (∀ G : Reln, Countable (model R u G) ∧ Infinite (model R u G) ∧
        (∀ n : ℕ, n ≠ 0 → ∀ x : model R u G, n • x = 0 → x = 0) ∧
        ∀ x : model R u G, x ≠ 0 → HasType τ x) ∧
      (∀ x : common R u, x ≠ 0 → HasType τ x) ∧
      (∀ G H : Reln, (∃ f, Embeds G H f) ↔
         ∃ h : model R u G →+ model R u H, Function.Surjective h) ∧
      (∀ G H : Reln, (∃ f, Embeds G H f) ↔
         ∃ h : model R u G →+ model R u H, Function.Surjective h ∧
           Nonempty (common R u ≃+ h.ker)) := by
  obtain ⟨u⟩ := key_exists p
  let R := prescribed τ p
  exact ⟨u,code_continuous R u,code_injective R u,
    fun G => ⟨model_countable R u G,model_infinite R u G,
      fun _ => model_torsion_free R u G,homogeneous finite⟩,
    common_type finite,reduction R u,fixed_kernel R u⟩

def completeGraph : Reln := fun i j => decide (i ≠ j)

theorem prescribed_source {p : ℕ} [Fact p.Prime] (R : Budget p) (u : Key p) (H : Reln)
    (irreflexive : ∀ i, H i i = false) :
    (∃ f : ℕ → ℕ, Function.Injective f ∧ ∀ i j, i ≠ j → H (f i) (f j) = true) ↔
    ∃ h : model R u completeGraph →+ model R u H, Function.Surjective h ∧
      Nonempty (common R u ≃+ h.ker) := by
  rw [← fixed_kernel]
  constructor
  · rintro ⟨f,inj,e⟩
    refine ⟨f,inj,?_⟩
    intro i j
    by_cases t : i = j
    · subst j; simp [completeGraph,irreflexive]
    · simp [completeGraph,t,e i j t]
  · rintro ⟨f,h⟩
    exact ⟨f,h.inj,fun i j t => by rw [h.edge]; simp [completeGraph,t]⟩

theorem never_split {p : ℕ} [Fact p.Prime] {R : Budget p} {u : Key p} {H : Reln}
    {i j : ℕ} (ne : i ≠ j) (gap : H i j = false)
    (h : model R u completeGraph →+ model R u H) :
    ¬ ∃ s : model R u H →+ model R u completeGraph, Function.RightInverse s h := by
  apply no_section
  rintro ⟨f,hf⟩
  have a := hf.edge i j
  simp [gap,completeGraph,hf.inj.ne ne] at a

end OnePrime

#print axioms OnePrime.prescribed_reduction
#print axioms OnePrime.prescribed_source
#print axioms OnePrime.never_split
