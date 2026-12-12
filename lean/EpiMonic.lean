import EpiReduction

/-!
# Monomorphisms, pure monomorphisms and failure of splitting

On these same pairs of groups monomorphisms and epimorphisms in the same
direction give precisely the same test.
-/

noncomputable section
namespace OnePrime
open Finsupp
variable {p : ℕ} [Fact p.Prime]
variable {R : Budget p} {u : Key p} {G H : Reln} {f : ℕ → ℕ}

def injectNode (f : ℕ → ℕ) : Node → Node
  | .inl xs => realNode (xs.map f)
  | .inr i => .inr i

theorem respects_injection (h : Embeds G H f) :
    Respects (diagram G) (diagram H) (injectNode f) := by
  constructor
  · rintro ((_ | ⟨i,xs⟩) | ⟨t,a,r,k⟩)
    · rfl
    · change Encodable.encode (table H ((i::xs).map f)) + 1 =
        Encodable.encode (table G (i::xs)) + 1
      rw [match_table h]
    · rfl
  · rintro ((_ | ⟨i,xs⟩) | ⟨t,a,(_|r),k⟩) <;> rfl

theorem inject_node (inj : Function.Injective f) : Function.Injective (injectNode f) := by
  rintro (x|x) (y|y) e
  · exact congrArg Sum.inl (List.map_injective_iff.mpr inj (Sum.inl.inj e))
  · contradiction
  · contradiction
  · exact e

def Pure {L M : Type} [AddCommGroup L] [AddCommGroup M] (h : L →+ M) : Prop :=
  Function.Injective h ∧ ∀ n : ℕ, n ≠ 0 → ∀ x, (∃ y, n • y = h x) → ∃ z, n • z = x

theorem pure_send (R : Budget p) (u : Key p) {g : Node → Node}
    (h : Respects (diagram G) (diagram H) g) (inj : Function.Injective g) :
    Pure (send R u h) := by
  constructor
  · intro x y e
    have a : shove g x.val = shove g y.val := congrArg Subtype.val e
    exact Subtype.ext (Prod.ext (mapDomain_injective inj (congrArg Prod.fst a))
      (mapDomain_injective inj (congrArg Prod.snd a)))
  · intro n hn x e
    rw [divide_iff hn] at e ⊢
    let z := (n:ℚ)⁻¹ • x.val
    have ht : shove g z ∈ model R u H := by
      have eq : shove g z = (n:ℚ)⁻¹ • (send R u h x).val := by
        change shove g ((n:ℚ)⁻¹ • x.val) = (n:ℚ)⁻¹ • shove g x.val
        apply Prod.ext <;> simp [mapDomain_smul]
      rw [eq]
      exact e
    refine ⟨⟨fun i => ?_,fun i => ?_⟩,?_⟩
    · have a : mapDomain g z.1 (g i) ∈ R.allowed := ht.1.1 (g i)
      rwa [mapDomain_apply inj] at a
    · have a : mapDomain g z.2 (g i) ∈ R.allowed := ht.1.2 (g i)
      rwa [mapDomain_apply inj] at a
    · intro i
      have a : tiny 0 (signal u (diagram H) (shove g z) (g i)) := ht.2 (g i)
      rwa [signal_natural u h,mapDomain_apply inj] at a

theorem monic_extract (h : model R u G →+ model R u H) (inj : Function.Injective h) :
    ∃ f, Embeds G H f := by
  apply extract (recover h)
  intro z
  have row : (recover h).row root = 0 := by
    ext j
    by_contra a
    have e : colour H j = 0 := (recover h).colour root j a
    exact a (by rw [(colour_zero H j).mp e,z]; rfl)
  have b : h (base R u (diagram G) root) = 0 := by
    apply phi_injective
    rw [read_base,row,map_zero,map_zero]
  have x := inj (b.trans (map_zero h).symm)
  have a := congrArg (fun v => phi R u (diagram G) v root) x
  simp [phi_base] at a

theorem same_direction (R : Budget p) (u : Key p) (G H : Reln) :
    ((∃ f, Embeds G H f) ↔ ∃ h : model R u G →+ model R u H, Function.Injective h) ∧
    ((∃ f, Embeds G H f) ↔ ∃ h : model R u G →+ model R u H, Pure h) := by
  have a : (∃ f, Embeds G H f) → ∃ h : model R u G →+ model R u H, Pure h := by
    rintro ⟨f,hf⟩
    exact ⟨_,pure_send R u (respects_injection hf) (inject_node hf.inj)⟩
  refine ⟨⟨?_,fun ⟨h,i⟩ => monic_extract h i⟩,a,fun ⟨h,i⟩ => monic_extract h i.1⟩
  intro e
  obtain ⟨h,i⟩ := a e
  exact ⟨h,i.1⟩

theorem no_section (h : model R u G →+ model R u H) (no : ¬ ∃ f, Embeds H G f) :
    ¬ ∃ s : model R u H →+ model R u G, Function.RightInverse s h := by
  rintro ⟨s,e⟩
  exact no (monic_extract s e.injective)

end OnePrime

#print axioms OnePrime.pure_send
#print axioms OnePrime.monic_extract
#print axioms OnePrime.same_direction
#print axioms OnePrime.no_section
