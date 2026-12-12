import EpiDensity
import EpiTransport
import EpiChains
import EpiPath
import Mathlib.SetTheory.Cardinal.Finsupp

/-!
# Equivalence of induced embeddings and abstract epimorphisms

All groups below are actual additive subgroups of two copies of the
rational direct sum on a fixed countable set.
-/

noncomputable section
namespace OnePrime

variable {p : ℕ} [Fact p.Prime]
variable (R : Budget p) (u : Key p)

abbrev model (G : Reln) := group R u (diagram G)

theorem model_countable (G : Reln) : Countable (model R u G) := by
  letI : Countable (Vec Node) := Cardinal.mk_le_aleph0_iff.mp (by
    rw [Vec,Cardinal.mk_finsupp_of_infinite']
    exact max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0)
  infer_instance

theorem model_infinite (G : Reln) : Infinite (model R u G) := by
  let f (n : ℕ) := base R u (diagram G) (realNode [n])
  apply Infinite.of_injective f
  intro i j e
  have a := congrArg (fun y => phi R u (diagram G) y (realNode [i])) e
  by_contra ne
  have h : realNode [j] ≠ realNode [i] := by simpa [realNode] using Ne.symm ne
  simp [f,phi_base,Finsupp.single_eq_of_ne h] at a

theorem model_torsion_free (G : Reln) {n : ℕ} (hn : n ≠ 0)
    (x : model R u G) (h : n • x = 0) : x = 0 := by
  have nz : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have e : n • x.val = 0 := by
    simpa only [AddSubgroup.coe_nsmul,AddSubgroup.coe_zero] using congrArg Subtype.val h
  rw [← Nat.cast_smul_eq_nsmul ℚ] at e
  apply Subtype.ext
  change x.val = 0
  rw [← inv_smul_smul₀ nz x.val,e,smul_zero]

theorem reduction (G H : Reln) :
    (∃ f, Embeds G H f) ↔
    ∃ h : model R u G →+ model R u H, Function.Surjective h := by
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨send R u (respects_extend hf),send_surjective R u (respects_extend hf)
      (extend_onto H f)⟩
  · rintro ⟨h,onto⟩
    obtain ⟨i,hi⟩ := reached h onto root
    have e : colour G i = 0 := ((recover h).colour i root hi).symm
    have t := (colour_zero G i).mp e
    subst i
    exact extract (recover h) hi

theorem one_prime (R : Budget p) :
    ∃ v : Key p, ∀ G H : Reln, (∃ f, Embeds G H f) ↔
      ∃ h : model R v G →+ model R v H, Function.Surjective h := by
  obtain ⟨v⟩ := key_exists p
  exact ⟨v,reduction R v⟩

end OnePrime

#print axioms OnePrime.model_countable
#print axioms OnePrime.model_infinite
#print axioms OnePrime.model_torsion_free
#print axioms OnePrime.reduction
#print axioms OnePrime.one_prime
